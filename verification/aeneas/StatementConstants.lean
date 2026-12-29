import Aeneas.Extract.Extract

open Lean

namespace StatementConstants

/-- A module is a library module when the search path finds it in a directory that the check did not
write: the check records the modules it writes in `module-keys.tsv` in each of its output directories. -/
def libraryModule (module : Name) : IO Bool := do
  for entry in ← searchPathRef.get do
    if ← (modToFilePath entry module "olean").pathExists then
      return !(← (entry / "module-keys.tsv").pathExists)
  throw <| IO.userError s!"Module is not on the search path: {module}"

/-- The Rust paths that the extractor attributes give each declaration, with the attribute. -/
def attributePaths (env : Environment) : Std.HashMap String (Array (String × String)) := Id.run do
  let mut paths : Std.HashMap String (Array (String × String)) := {}
  let entries :=
    (Aeneas.Extract.rustFuns.ext.getState env).map (fun (path, _, info) => ("rust_fun", path, info.extract)) ++
    (Aeneas.Extract.rustConsts.ext.getState env).map (fun (path, _, info) => ("rust_const", path, info.extract)) ++
    (Aeneas.Extract.rustTypes.ext.getState env).map (fun (path, _, info) => ("rust_type", path, info.extract)) ++
    (Aeneas.Extract.rustTraitImpls.ext.getState env).map
      (fun (path, _, info) => ("rust_trait_impl", path, info.extract)) ++
    (Aeneas.Extract.rustTraitDecls.ext.getState env).map (fun (path, _, info) => ("rust_trait", path, info.extract))
  for (source, path, extract) in entries do
    if let some name := extract then
      paths := paths.insert name ((paths.getD name #[]).push (source, path))
  return paths

/-- The Rust path that opens an extractor documentation comment: `[path]`, `Trait implementation: [path]` or
`Trait declaration: [path]` on the first line. -/
def documentedPath (doc : String) : Option String := Id.run do
  let line := (doc.splitOn "\n").headD ""
  let mut rest := line
  for label in ["Trait implementation: ", "Trait declaration: "] do
    if rest.startsWith label then rest := (rest.splitOn label).getD 1 ""
  let chars := rest.toList
  if chars.head? != some '[' then return none
  let mut depth := 0
  let mut path : List Char := []
  for char in chars do
    if char == '[' then depth := depth + 1
    if char == ']' then
      depth := depth - 1
      if depth == 0 then
        let found := String.ofList path.reverse |>.drop 1 |>.toString
        let crate := (found.splitOn "::").headD ""
        let named := !crate.isEmpty && crate.all (fun c => c.isAlphanum || c == '_')
        return if named && crate.length < found.length then some found else none
    path := char :: path
  return none

mutual
/-- `e` with the constant at its head unfolded to its definition and each primitive projection of a
constructor application at its head reduced, until neither applies. -/
partial def unfolded (env : Environment) (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  match e.getAppFn with
  | .const name levels => match env.find? name with
    | some (.defnInfo info) =>
      unfolded env ((info.value.instantiateLevelParams info.levelParams levels).beta e.getAppArgs)
    | _ => e
  | .proj typeName index body =>
    let value := match env.find? typeName with
      | some (.inductInfo info) => match info.ctors with
        | [ctor] => fieldValue env ctor info.numParams index body
        | _ => none
      | _ => none
    match value with
    | some value => unfolded env (mkAppN value e.getAppArgs)
    | none => e
  | _ => e

/-- The value that the structure value `e` gives the field `index`, when `e` unfolds to an application of
the constructor `ctor` of a structure with `params` parameters. -/
partial def fieldValue (env : Environment) (ctor : Name) (params index : Nat) (e : Expr) : Option Expr :=
  let e := unfolded env e
  if e.isAppOf ctor then e.getAppArgs[params + index]? else none
end

/-- For an application of the projection function `name` to `args`, when the structure argument unfolds to a
constructor application: the parameters, the structure argument and the value of the field applied to the
remaining arguments. -/
def projected (env : Environment) (name : Name) (args : Array Expr) : Option (Array Expr × Expr × Expr) := do
  let info ← env.getProjectionFnInfo? name
  let subject ← args[info.numParams]?
  let value ← fieldValue env info.ctorName info.numParams info.i subject
  return (args.extract 0 info.numParams, subject,
    (mkAppN value (args.extract (info.numParams + 1) args.size)).headBeta)

/-- Each constant that an expression names, with the head constant of the application of which the
occurrence is an argument, or `Name.anonymous` for any other position. An application of a projection
function whose structure argument unfolds to a constructor application names what the value of the field
applied to the remaining arguments names; the structure argument then has the head constant of that value as
its head. -/
partial def occurrences (env : Environment) (e : Expr) (context : Name) (found : Std.HashSet (Name × Name)) :
    Std.HashSet (Name × Name) :=
  match e with
  | .const name _ => found.insert (name, context)
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const name _ =>
      let found := found.insert (name, context)
      match projected env name args with
      | some (params, subject, value) =>
        let head := match value.getAppFn with
          | .const method _ => method
          | _ => name
        let found := params.foldl (fun found arg => occurrences env arg name found) found
        occurrences env value context (occurrences env subject head found)
      | none => args.foldl (fun found arg => occurrences env arg name found) found
    | fn => args.foldl (fun found arg => occurrences env arg .anonymous found) (occurrences env fn .anonymous found)
  | .lam _ type body _ | .forallE _ type body _ =>
    occurrences env body .anonymous (occurrences env type .anonymous found)
  | .letE _ type value body _ =>
    occurrences env body .anonymous (occurrences env value .anonymous (occurrences env type .anonymous found))
  | .mdata _ body => occurrences env body context found
  | .proj typeName _ body => occurrences env body .anonymous (found.insert (typeName, .anonymous))
  | _ => found

/-- The constant that a definition has as its value up to eta-reduction, without other application or
binder: the definition is an alias of that constant. -/
def aliasTarget : ConstantInfo → Option Name
  | .defnInfo value => match value.value.consumeMData.eta with
    | .const target _ => some target
    | _ => none
  | _ => none

/-- The constant that `name` names through its aliases. -/
partial def aliased (env : Environment) (name : Name) : Name :=
  match env.find? name >>= aliasTarget with
  | some target => aliased env target
  | none => name

/-- The expressions through which the reach follows a constant: a definition through its type and value (an
alias through its type only), an inductive type through its type and the types of its constructors, any other
constant through its type. -/
def followedExpressions (env : Environment) (info : ConstantInfo) : Array Expr :=
  match info with
  | .defnInfo value => if (aliasTarget info).isSome then #[value.type] else #[value.type, value.value]
  | .inductInfo value => value.ctors.foldl (fun types ctor =>
      match env.find? ctor with
      | some info => types.push info.type
      | none => types) #[value.type]
  | info => #[info.type]

/-- The positions of a constant: those in which it occurs and, for each alias of it, the positions of the
alias. -/
partial def positions (contexts : Std.HashMap Name (Std.HashSet Name)) (aliases : Std.HashMap Name (Array Name))
    (name : Name) : Std.HashSet Name :=
  (aliases.getD name #[]).foldl (fun found alias => (positions contexts aliases alias).toList.foldl
    (fun found context => found.insert context) found) (contexts.getD name {})

inductive Stop where
  | record (source path : String)
  | bodiless

/-- How the reach treats a constant outside the library modules: `none` follows it. -/
def classify (env : Environment) (paths : Std.HashMap String (Array (String × String))) (info : ConstantInfo) :
    IO (Option (Array Stop)) := do
  if let some found := paths.get? info.name.toString then
    return some (found.map fun (source, path) => .record source path)
  if let some doc ← findDocString? env info.name then
    if let some path := documentedPath doc then return some #[.record "doc" path]
  match info with
  | .axiomInfo _ | .opaqueInfo _ => return some #[.bodiless]
  | _ => return none

/-- Prints one `theorem` line for each name and one `constant` line for each constant outside the library
modules at which the reach from its statement stops. -/
def report (stem : String) (theorems : List String) : CoreM Unit := do
  let env ← getEnv
  let paths := attributePaths env
  let mut libraries : Std.HashMap Name Bool := {}
  let mut stops : Std.HashMap Name (Option (Array Stop)) := {}
  for theoremName in theorems do
    let start := theoremName.toName
    let some (.thmInfo value) := env.find? start | throwError "Not a theorem: {theoremName}"
    IO.println s!"theorem\t{stem}\t{theoremName}"
    let mut seen : NameSet := NameSet.empty.insert start
    let mut queue : Array (Name × Array Expr × Option Name) := #[(start, #[value.type], none)]
    let mut users : Std.HashMap Name (ConstantInfo × Name × Array Stop × Array Name) := {}
    let mut contexts : Std.HashMap Name (Std.HashSet Name) := {}
    let mut aliases : Std.HashMap Name (Array Name) := {}
    let mut next := 0
    while h : next < queue.size do
      let (current, expressions, target) := queue[next]
      next := next + 1
      let found := expressions.foldl (fun found e => occurrences env e .anonymous found) {}
      let mut edges : Array (Name × Option Name) := found.toArray.map fun (name, context) => (name, some context)
      if let some name := target then edges := edges.push (name, none)
      for (name, context) in edges do
        if name == current then continue
        let some info := env.find? name | throwError "Unknown constant {name} in {current}"
        let some module := env.getModuleIdxFor? name >>= (env.allImportedModuleNames[·.toNat]?)
          | throwError "Constant without a module: {name}"
        let library ← match libraries.get? module with
          | some known => pure known
          | none => do
            let known ← libraryModule module
            libraries := libraries.insert module known
            pure known
        if library then continue
        let stop ← match stops.get? name with
          | some known => pure known
          | none => do
            let known ← classify env paths info
            stops := stops.insert name known
            pure known
        match context with
        | some context => contexts := contexts.insert name ((contexts.getD name {}).insert context)
        | none => aliases := aliases.insert name ((aliases.getD name #[]).push current)
        match stop with
        | some found =>
          let (_, _, _, names) := users.getD name (info, module, found, #[])
          if !names.contains current then
            users := users.insert name (info, module, found, names.push current)
        | none =>
          if !seen.contains name then
            seen := seen.insert name
            queue := queue.push (name, followedExpressions env info, aliasTarget info)
    let reached := users.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    for (name, info, module, found, names) in reached do
      let kind := match info.type.getForallBody with
        | .sort level => if level.isNeverZero then "type" else "value"
        | _ => "value"
      let heads := ((positions contexts aliases name).fold (fun (heads : Std.HashSet String) head =>
        heads.insert (if head.isAnonymous then "-" else if env.isProjectionFn head then s!"field:{head}"
          else (aliased env head).toString)) {}).toArray.qsort (· < ·)
      let names := String.intercalate " " (names.map toString).toList
      for stop in found do
        let (source, path) := match stop with
          | .record source path => (source, path)
          | .bodiless => ("none", "-")
        IO.println s!"constant\t{stem}\t{theoremName}\t{name}\t{module}\t{source}\t{path}\t{kind}\t{String.intercalate " " heads.toList}\t{names}"

end StatementConstants
