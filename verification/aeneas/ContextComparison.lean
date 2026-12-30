import Std

namespace Feelite.ContextComparison

inductive Result where
  | equal | unequal | typeError
  deriving DecidableEq, Repr

inductive ShapeFailure where
  | length | keySet
  deriving DecidableEq, Repr

mutual
  inductive Tree where
    | leaf (id : Nat) (answer : Result)
    | skip (id : Nat) (why : ShapeFailure)
    | branch (id : Nat) (children : Forest)
  inductive Forest where
    | nil
    | cons (head : Tree) (rest : Forest)
end

def listPair (id leftLength rightLength : Nat) (zipped : Forest) : Tree :=
  if leftLength = rightLength then .branch id zipped else .skip id .length

def contextPair (id leftLength rightLength : Nat) (aligned : Option Forest) : Tree :=
  if leftLength ≠ rightLength then .skip id .length
  else match aligned with
       | none => .skip id .keySet
       | some cs => .branch id cs

abbrev Observation := List Nat × Result

def visit (id : Nat) (o : Observation) : Observation := (id :: o.1, o.2)

def followedBy (a b : Observation) : Observation :=
  match a.2 with
  | .equal => (a.1 ++ b.1, b.2)
  | .unequal | .typeError => a

theorem followedBy_assoc (a b c : Observation) :
    followedBy (followedBy a b) c = followedBy a (followedBy b c) := by
  obtain ⟨a, ar⟩ := a
  obtain ⟨b, br⟩ := b
  cases ar <;> cases br <;> simp [followedBy, List.append_assoc]

theorem followedBy_prefix (id : Nat) (a b : Observation) :
    followedBy (visit id a) b = visit id (followedBy a b) := by
  obtain ⟨a, ar⟩ := a
  cases ar <;> rfl

mutual
  def specification : Tree → Observation
    | .leaf id answer => ([id], answer)
    | .skip id _ => ([id], .unequal)
    | .branch id cs => visit id (specificationForest cs)
  def specificationForest : Forest → Observation
    | .nil => ([], .equal)
    | .cons t ts => followedBy (specification t) (specificationForest ts)
end

abbrev Frame := Tree × Forest
abbrev State := Tree × List Frame

inductive Move where
  | halt (id : Nat) (answer : Result)
  | advance (id : Nat) (state : State)

def resume (id : Nat) : List Frame → Move
  | [] => .halt id .equal
  | (t, .nil) :: rest => .advance id (t, rest)
  | (t, .cons sibling more) :: rest => .advance id (t, (sibling, more) :: rest)

def step : State → Move
  | (.leaf id .equal, stack) => resume id stack
  | (.leaf id .unequal, _) => .halt id .unequal
  | (.leaf id .typeError, _) => .halt id .typeError
  | (.skip id _, _) => .halt id .unequal
  | (.branch id .nil, stack) => resume id stack
  | (.branch id (.cons t .nil), stack) => .advance id (t, stack)
  | (.branch id (.cons t (.cons sibling more)), stack) =>
    .advance id (t, (sibling, more) :: stack)

def stackSpec : List Frame → Observation
  | [] => ([], .equal)
  | (t, ts) :: rest =>
    followedBy (specificationForest (.cons t ts)) (stackSpec rest)

def stateSpec (s : State) : Observation :=
  followedBy (specification s.1) (stackSpec s.2)

def moveSpec : Move → Observation
  | .halt id answer => ([id], answer)
  | .advance id s => visit id (stateSpec s)

theorem resume_sound (id : Nat) (stk : List Frame) :
    moveSpec (resume id stk) = visit id (stackSpec stk) := by
  cases stk with
  | nil => rfl
  | cons f rest =>
    obtain ⟨t, ts⟩ := f
    cases ts <;> simp [resume, moveSpec, stateSpec, stackSpec, specificationForest, followedBy_assoc]
    case nil =>
      rcases h : specification t with ⟨trace, answer⟩
      cases answer <;> simp [followedBy]

theorem step_sound (s : State) : moveSpec (step s) = stateSpec s := by
  obtain ⟨t, stk⟩ := s
  cases t with
  | leaf id answer =>
    cases answer with
    | equal =>
      rw [step, resume_sound]
      rfl
    | unequal => rfl
    | typeError => rfl
  | skip id why => rfl
  | branch id cs =>
    cases cs with
    | nil => simp [step, stateSpec, specification, specificationForest, resume_sound, followedBy, visit]
    | cons t ts =>
      cases ts with
      | nil =>
        simp [step, moveSpec, stateSpec, specification, specificationForest, followedBy_prefix]
        rcases h : specification t with ⟨trace, answer⟩
        cases answer <;> simp [followedBy]
      | cons sibling more =>
        simp [step, stateSpec, moveSpec, specification, specificationForest,
          stackSpec, followedBy_prefix, followedBy_assoc]

mutual
  def treeWeight : Tree → Nat
    | .leaf .. | .skip .. => 1
    | .branch _ cs => 1 + forestWeight cs
  def forestWeight : Forest → Nat
    | .nil => 0
    | .cons t ts => 1 + treeWeight t + forestWeight ts
end

def stackWeight : List Frame → Nat
  | [] => 0
  | (t, ts) :: rest => 1 + treeWeight t + forestWeight ts + stackWeight rest

def weight (s : State) : Nat := treeWeight s.1 + stackWeight s.2

theorem resume_decreases {id : Nat} {stk : List Frame} {ev : Nat} {next : State}
    (h : resume id stk = .advance ev next) : weight next < stackWeight stk := by
  cases stk with
  | nil => simp [resume] at h
  | cons f rest =>
    obtain ⟨t, ts⟩ := f
    cases ts <;> simp [resume] at h <;> obtain ⟨_, rfl⟩ := h <;>
      simp [weight, stackWeight, forestWeight] <;> omega

theorem step_decreases {s next : State} {id : Nat}
    (h : step s = .advance id next) : weight next < weight s := by
  obtain ⟨t, stk⟩ := s
  cases t with
  | leaf ev answer =>
    cases answer with
    | equal =>
      have hw : weight next < stackWeight stk := resume_decreases (by simpa [step] using h)
      exact Nat.lt_of_lt_of_le hw (by simp [weight, treeWeight])
    | unequal => simp [step] at h
    | typeError => simp [step] at h
  | skip ev why => simp [step] at h
  | branch ev cs =>
    cases cs with
    | nil =>
      have hw : weight next < stackWeight stk := resume_decreases (by simpa [step] using h)
      exact Nat.lt_of_lt_of_le hw (by simp [weight, treeWeight, forestWeight])
    | cons t ts =>
      cases ts <;> simp [step] at h <;> obtain ⟨_, rfl⟩ := h <;>
        simp [weight, stackWeight, treeWeight, forestWeight] <;> omega

def replay (fuel : Nat) (s : State) : Option Observation :=
  match fuel with
  | 0 => none
  | n+1 =>
    match step s with
    | .halt id answer => some ([id], answer)
    | .advance id next => (replay n next).map (visit id)

theorem replay_exact (fuel : Nat) (s : State) (h : weight s < fuel) :
    replay fuel s = some (stateSpec s) := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    cases hs : step s with
    | halt id answer =>
      have he := step_sound s
      simpa [replay, hs, moveSpec] using congrArg some he
    | advance id next =>
      have hnext := step_decreases hs
      have hn : weight next < n := by omega
      have he := step_sound s
      simpa [replay, hs, moveSpec, ih next hn] using congrArg some he

def flip (negate : Bool) (o : Observation) : Observation :=
  match o.2 with
  | .equal => (o.1, if negate then .unequal else .equal)
  | .unequal => (o.1, if negate then .equal else .unequal)
  | .typeError => o

def compare (negate : Bool) (root : Tree) : Option Observation :=
  (replay (weight (root, []) + 1) (root, [])).map (flip negate)

theorem compare_exact (negate : Bool) (root : Tree) :
    compare negate root = some (flip negate (specification root)) := by
  have he := replay_exact (weight (root, []) + 1) (root, []) (by omega)
  simp [compare, he, stateSpec, stackSpec]
  rcases h : specification root with ⟨trace, answer⟩
  cases answer <;> simp [followedBy]

theorem terminal_does_not_visit_siblings (id : Nat) (stk : List Frame) :
    step (.leaf id .unequal, stk) = .halt id .unequal ∧
    step (.leaf id .typeError, stk) = .halt id .typeError := ⟨rfl,rfl⟩

theorem invalid_shape_skips_children (id l r : Nat) (zipped : Forest) (hne : l ≠ r) :
    specification (listPair id l r zipped) = ([id], .unequal) ∧
    specification (contextPair id l r (some zipped)) = ([id], .unequal) := by
  simp [listPair, contextPair, hne, specification]

theorem empty_and_bad_keys_distinct (id n : Nat) :
    specification (contextPair id n n none) = ([id], .unequal) ∧
    specification (contextPair id 0 0 (some .nil)) = ([id], .equal) := by
  simp [contextPair, specification, specificationForest, visit]

theorem error_not_inverted (negate : Bool) (trace : List Nat) :
    flip negate (trace, .typeError) = (trace, .typeError) := rfl

abbrev Event := Nat × Result

mutual
  def events : Tree → List Event
    | .leaf id answer => [(id, answer)]
    | .skip id _ => [(id, .unequal)]
    | .branch id cs => (id, .equal) :: forestEvents cs
  def forestEvents : Forest → List Event
    | .nil => []
    | .cons t ts => events t ++ forestEvents ts
end

def linear : List Event → Observation
  | [] => ([], .equal)
  | (id, .equal) :: rest => visit id (linear rest)
  | (id, .unequal) :: _ => ([id], .unequal)
  | (id, .typeError) :: _ => ([id], .typeError)

theorem linear_append (a b : List Event) :
    linear (a ++ b) = followedBy (linear a) (linear b) := by
  induction a with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨id, answer⟩ := e
    cases answer with
    | equal => simp only [List.cons_append, linear, ih, followedBy_prefix]
    | unequal => rfl
    | typeError => rfl

mutual
  theorem specification_is_linear (t : Tree) : specification t = linear (events t) := by
    cases t with
    | leaf id answer => cases answer <;> rfl
    | skip id why => rfl
    | branch id cs => simp [specification, events, linear, forest_specification_is_linear cs]
  theorem forest_specification_is_linear (cs : Forest) :
      specificationForest cs = linear (forestEvents cs) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [specificationForest, forestEvents, linear_append,
        specification_is_linear t, forest_specification_is_linear ts]
end

theorem linear_all_equal (xs : List Event) :
    (linear xs).2 = .equal ↔ ∀ e ∈ xs, e.2 = .equal := by
  induction xs with
  | nil => simp [linear]
  | cons e es ih =>
    obtain ⟨id, answer⟩ := e
    cases answer <;> simp [linear, visit, ih]

theorem linear_passes (xs : List Event) (h : ∀ e ∈ xs, e.2 = .equal) :
    linear xs = (xs.map Prod.fst, .equal) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have he : e.2 = .equal := h e (by simp)
    obtain ⟨id, answer⟩ := e
    have ht : ∀ e ∈ es, e.2 = .equal := fun e he => h e (List.mem_cons_of_mem _ he)
    change answer = .equal at he
    subst answer
    simp [linear, visit, ih ht]

theorem compare_first_failure {root : Tree} {good rest : List Event} {id : Nat} {bad : Result}
    (h : events root = good ++ (id,bad) :: rest)
    (hg : ∀ e ∈ good, e.2 = .equal) (hb : bad ≠ .equal) :
    compare false root = some (good.map Prod.fst ++ [id], bad) := by
  have hp := linear_passes good hg
  rw [compare_exact, specification_is_linear, h, linear_append, hp]
  cases bad <;> simp_all [linear, followedBy, flip]

theorem compare_equal_iff (root : Tree) :
    (∀ e ∈ events root, e.2 = .equal) ↔
      compare false root = some ((events root).map Prod.fst, .equal) := by
  constructor
  · intro h
    simp [compare_exact, specification_is_linear, linear_passes _ h, flip]
  · rw [compare_exact, specification_is_linear]
    intro h
    apply (linear_all_equal _).mp
    rcases he : linear (events root) with ⟨trace, answer⟩
    cases answer <;> simp_all [flip]

theorem resume_pops_last (id : Nat) (child : Tree) (rest : List Frame) :
    resume id ((child, .nil) :: rest) = .advance id (child, rest) := rfl

theorem descend_single_has_no_frame (id : Nat) (child : Tree) (stack : List Frame) :
    step (.branch id (.cons child .nil), stack) = .advance id (child, stack) := rfl

theorem inequality_only_flips_success (trace : List Nat) :
    flip true (trace, .equal) = (trace, .unequal) ∧
    flip true (trace, .unequal) = (trace, .equal) ∧
    flip true (trace, .typeError) = (trace, .typeError) := ⟨rfl,rfl,rfl⟩

#print axioms compare_first_failure
#print axioms compare_equal_iff
#print axioms replay_exact
#print axioms compare_exact
#print axioms terminal_does_not_visit_siblings

end Feelite.ContextComparison
