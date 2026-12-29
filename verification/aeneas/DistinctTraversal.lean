import ContextComparison
import DistinctOrder

open Std
namespace Feelite.DistinctTraversal

attribute [local instance] lexOrd

abbrev Cursor := DistinctOrder.Forest × DistinctOrder.Forest
def empty : Cursor := (.nil,.nil)

inductive Job
  | pair (a b : DistinctOrder.Tree)
  | leftEnd | rightEnd

abbrev Frame := Job × Cursor
abbrev State := Job × List Frame

inductive Move
  | halt (result : Ordering)
  | advance (state : State)

def take : Cursor → Option Frame
  | (.nil, .nil) => none
  | (.nil, .cons ..) => some (.leftEnd,empty)
  | (.cons .., .nil) => some (.rightEnd,empty)
  | (.cons x xs, .cons y ys) => some (.pair x y,(xs,ys))

def headCompare (a b : DistinctOrder.Head) (xs ys : DistinctOrder.Forest) : Ordering :=
  compare (DistinctOrder.headKey a xs.length) (DistinctOrder.headKey b ys.length)

def resume : List Frame → Move
  | [] => .halt .eq
  | (job, tail) :: stk =>
    match take tail with
    | none => .advance (job,stk)
    | some frame => .advance (job,frame :: stk)

def descend (cs : Cursor) (stk : List Frame) : Move :=
  match take cs with
  | none => resume stk
  | some (next,tail) =>
    match take tail with
    | none => .advance (next,stk)
    | some frame => .advance (next,frame :: stk)

def step : State → Move
  | (.leftEnd,_) => .halt .lt
  | (.rightEnd,_) => .halt .gt
  | (.pair (.node a xs) (.node b ys),stk) =>
    match headCompare a b xs ys with
    | .lt => .halt .lt
    | .gt => .halt .gt
    | .eq => descend (xs,ys) stk

def pack : Ordering → ContextComparison.Result
  | .lt => .unequal
  | .eq => .equal
  | .gt => .typeError

def unpack : ContextComparison.Result → Ordering
  | .unequal => .lt
  | .equal => .eq
  | .typeError => .gt

@[simp] theorem unpack_pack (o : Ordering) : unpack (pack o) = o := by cases o <;> rfl

mutual
  def projectPair : DistinctOrder.Tree → DistinctOrder.Tree → ContextComparison.Tree
    | .node a xs, .node b ys =>
      match headCompare a b xs ys with
      | .lt => .leaf 0 (pack .lt)
      | .gt => .leaf 0 (pack .gt)
      | .eq => .branch 0 (projectForest xs ys)
  termination_by a _ => sizeOf a
  def projectForest : DistinctOrder.Forest → DistinctOrder.Forest → ContextComparison.Forest
    | .nil, .nil => .nil
    | .nil, .cons .. => .cons (.leaf 0 (pack .lt)) .nil
    | .cons .., .nil => .cons (.leaf 0 (pack .gt)) .nil
    | .cons x xs, .cons y ys => .cons (projectPair x y) (projectForest xs ys)
  termination_by a _ => sizeOf a
end

def project : Job → ContextComparison.Tree
  | .pair a b => projectPair a b
  | .leftEnd => .leaf 0 (pack .lt)
  | .rightEnd => .leaf 0 (pack .gt)

def forest (p : Cursor) : ContextComparison.Forest := projectForest p.1 p.2

def frame (f : Frame) : ContextComparison.Frame := (project f.1,forest f.2)
def state (s : State) : ContextComparison.State := (project s.1,s.2.map frame)

def move : Move → ContextComparison.Move
  | .halt result => .halt 0 (pack result)
  | .advance next => .advance 0 (state next)

theorem forest_take (p : Cursor) :
    forest p = match take p with
      | none => .nil
      | some (j,t) => .cons (project j) (forest t) := by
  obtain ⟨xs,ys⟩ := p
  cases xs <;> cases ys <;> simp [forest,take,project,projectForest,empty]

theorem resume_commutes (stk : List Frame) :
    move (resume stk) = ContextComparison.resume 0 (stk.map frame) := by
  cases stk with
  | nil => rfl
  | cons f stk =>
    obtain ⟨j,t⟩ := f
    have ht := forest_take t
    cases h : take t with
    | none =>
      simp only [h] at ht
      simp [resume,h,move,state,frame,ContextComparison.resume,ht]
    | some n =>
      obtain ⟨j',t'⟩ := n
      simp only [h] at ht
      simp [resume,h,move,state,frame,ContextComparison.resume,ht]

theorem descend_commutes (p : Cursor) (stk : List Frame) :
    move (descend p stk) = ContextComparison.step (.branch 0 (forest p),stk.map frame) := by
  have hp := forest_take p
  cases h : take p with
  | none =>
    simp only [h] at hp
    simpa [descend,h,ContextComparison.step,hp] using resume_commutes stk
  | some n =>
    obtain ⟨j,t⟩ := n
    simp only [h] at hp
    have ht := forest_take t
    cases h' : take t with
    | none =>
      simp only [h'] at ht
      simp [descend,h,h',move,state,ContextComparison.step,hp,ht]
    | some n' =>
      obtain ⟨j',t'⟩ := n'
      simp only [h'] at ht
      simp [descend,h,h',move,state,frame,ContextComparison.step,hp,ht]

theorem step_commutes (s : State) : move (step s) = ContextComparison.step (state s) := by
  obtain ⟨j,stk⟩ := s
  cases j with
  | leftEnd => rfl
  | rightEnd => rfl
  | pair a b =>
    cases a with | node a xs =>
    cases b with | node b ys =>
    cases h : headCompare a b xs ys with
    | lt => simp [step,state,project,projectPair,h,move,pack,ContextComparison.step]
    | gt => simp [step,state,project,projectPair,h,move,pack,ContextComparison.step]
    | eq => simpa [step,state,project,projectPair,h,forest] using descend_commutes (xs,ys) stk

def weight (s : State) := ContextComparison.weight (state s)

theorem step_decreases {s next : State} (h : step s = .advance next) :
    weight next < weight s := by
  have hc : ContextComparison.step (state s) = .advance 0 (state next) := by
    rw [← step_commutes, h]
    rfl
  exact ContextComparison.step_decreases hc

def run (s : State) : Ordering :=
  match _h : step s with
  | .halt x => x
  | .advance next => run next
termination_by weight s
decreasing_by exact step_decreases _h

def obs (o : ContextComparison.Observation) : Ordering := unpack o.2

theorem obs_visit (id : Nat) (o : ContextComparison.Observation) : obs (ContextComparison.visit id o) = obs o := rfl

theorem obs_then (a b : ContextComparison.Observation) :
    obs (ContextComparison.followedBy a b) = (obs a).then (obs b) := by
  obtain ⟨tr,r⟩ := a
  cases r <;> rfl

theorem run_exact (s : State) : run s = obs (ContextComparison.stateSpec (state s)) := by
  rw [run]
  have h := step_commutes s
  split
  next r hs =>
    rw [hs] at h
    rw [← ContextComparison.step_sound, ← h]
    simp [move,ContextComparison.moveSpec,obs]
  next next hs =>
    rw [hs] at h
    rw [← ContextComparison.step_sound, ← h]
    have hd := step_decreases hs
    rw [run_exact next]
    simp [move,ContextComparison.moveSpec,obs_visit]
termination_by weight s
decreasing_by assumption

mutual
  theorem pair_spec (a b : DistinctOrder.Tree) :
      obs (ContextComparison.specification (projectPair a b)) = DistinctOrder.deepCmp a b := by
    cases a with | node a xs =>
    cases b with | node b ys =>
    rw [DistinctOrder.deepCmp]
    change _ = (headCompare a b xs ys).then (DistinctOrder.forestCmp xs ys)
    cases h : headCompare a b xs ys with
    | lt =>
      simp [projectPair,h,ContextComparison.specification,obs,pack,unpack]
    | gt =>
      simp [projectPair,h,ContextComparison.specification,obs,pack,unpack]
    | eq =>
      simpa [projectPair,h,ContextComparison.specification,obs_visit] using forest_spec xs ys
  termination_by sizeOf a
  theorem forest_spec (xs ys : DistinctOrder.Forest) :
      obs (ContextComparison.specificationForest (projectForest xs ys)) = DistinctOrder.forestCmp xs ys := by
    cases xs <;> cases ys
    · simp [projectForest,ContextComparison.specificationForest,DistinctOrder.forestCmp,obs,unpack]
    · simp [projectForest,ContextComparison.specificationForest,ContextComparison.specification,ContextComparison.followedBy,obs,pack,unpack,DistinctOrder.forestCmp]
    · simp [projectForest,ContextComparison.specificationForest,ContextComparison.specification,ContextComparison.followedBy,obs,pack,unpack,DistinctOrder.forestCmp]
    · rename_i a xs b ys
      simp only [projectForest,ContextComparison.specificationForest,obs_then,pair_spec a b,forest_spec xs ys,DistinctOrder.forestCmp]
  termination_by sizeOf xs
end

def builtin (a b : DistinctOrder.Tree) := run (.pair a b,[])

theorem builtin_exact (a b : DistinctOrder.Tree) : builtin a b = DistinctOrder.deepCmp a b := by
  rw [builtin,run_exact]
  change obs (ContextComparison.followedBy (ContextComparison.specification (projectPair a b)) ([],.equal)) = DistinctOrder.deepCmp a b
  rw [obs_then,pair_spec]
  cases DistinctOrder.deepCmp a b <;> rfl

def index (a b : DistinctOrder.Tree) : Ordering :=
  (compare (DistinctOrder.usage a) (DistinctOrder.usage b)).then (builtin a b)

theorem index_exact (a b : DistinctOrder.Tree) : index a b = DistinctOrder.indexCmp a b := by
  simp [index,DistinctOrder.indexCmp,builtin_exact]

theorem index_identity (a b : DistinctOrder.Tree) : index a b = .eq ↔ DistinctOrder.Ident a b := by
  rw [index_exact,DistinctOrder.index_equal_iff]

theorem differing_root_short_circuits (a b : DistinctOrder.Head) (xs ys : DistinctOrder.Forest) (stk : List Frame)
    (h : headCompare a b xs ys ≠ .eq) :
    step (.pair (.node a xs) (.node b ys),stk) = .halt (headCompare a b xs ys) := by
  cases hc : headCompare a b xs ys <;> simp_all [step]

theorem first_mismatch (a b : DistinctOrder.Tree)
    {good rest : List ContextComparison.Event} {id : Nat} {bad : ContextComparison.Result}
    (h : ContextComparison.events (projectPair a b) = good ++ (id,bad) :: rest)
    (hg : ∀ e ∈ good, e.2 = .equal) (hb : bad ≠ .equal) :
    builtin a b = unpack bad := by
  have hf := ContextComparison.compare_first_failure h hg hb
  have hn := ContextComparison.compare_exact false (projectPair a b)
  rw [hf] at hn
  have hs : ContextComparison.flip false (ContextComparison.specification (projectPair a b)) =
      ContextComparison.specification (projectPair a b) := by
    obtain ⟨tr,r⟩ := ContextComparison.specification (projectPair a b)
    cases r <;> rfl
  rw [hs] at hn
  have he : (good.map Prod.fst ++ [id],bad) = ContextComparison.specification (projectPair a b) :=
    Option.some.inj hn
  rw [builtin_exact, ← pair_spec a b, ← he]
  rfl

theorem index_size_short_circuits (a b : DistinctOrder.Tree)
    (h : compare (DistinctOrder.usage a) (DistinctOrder.usage b) ≠ .eq) :
    index a b = compare (DistinctOrder.usage a) (DistinctOrder.usage b) := by
  cases hc : compare (DistinctOrder.usage a) (DistinctOrder.usage b) <;> simp_all [index]

mutual
  def height : ContextComparison.Tree → Nat
    | .leaf .. | .skip .. => 1
    | .branch _ children => forestHeight children + 1
  def forestHeight : ContextComparison.Forest → Nat
    | .nil => 0
    | .cons t ts => max (height t) (forestHeight ts)
end

def pendingHeight : List ContextComparison.Frame → Nat
  | [] => 0
  | (t,ts) :: stk =>
    max (max (height t) (forestHeight ts) + stk.length + 1) (pendingHeight stk)

def capacity (s : ContextComparison.State) : Nat :=
  max (height s.1 + s.2.length) (pendingHeight s.2)

theorem height_pos (t : ContextComparison.Tree) : 0 < height t := by
  cases t <;> simp [height]

theorem resume_capacity {id ev : Nat} {stk : List ContextComparison.Frame}
    {next : ContextComparison.State}
    (h : ContextComparison.resume id stk = .advance ev next) :
    capacity next ≤ pendingHeight stk := by
  cases stk with
  | nil => simp [ContextComparison.resume] at h
  | cons f stk =>
    obtain ⟨j,tail⟩ := f
    cases tail <;> simp [ContextComparison.resume] at h <;> obtain ⟨_,rfl⟩ := h <;>
      simp [capacity,pendingHeight,forestHeight] <;> omega

theorem step_capacity {s next : ContextComparison.State} {id : Nat}
    (h : ContextComparison.step s = .advance id next) : capacity next ≤ capacity s := by
  obtain ⟨t,stk⟩ := s
  cases t with
  | leaf label answer =>
    cases answer with
    | equal =>
      exact Nat.le_trans (resume_capacity (by simpa [ContextComparison.step] using h))
        (Nat.le_max_right _ _)
    | unequal => simp [ContextComparison.step] at h
    | typeError => simp [ContextComparison.step] at h
  | skip id why => simp [ContextComparison.step] at h
  | branch label cs =>
    cases cs with
    | nil =>
      exact Nat.le_trans (resume_capacity (by simpa [ContextComparison.step] using h))
        (Nat.le_max_right _ _)
    | cons j tail =>
      cases tail <;> simp [ContextComparison.step] at h <;> obtain ⟨_,rfl⟩ := h <;>
        simp [capacity,pendingHeight,height,forestHeight] <;> omega

inductive Reach : State → State → Prop where
  | root (s) : Reach s s
  | next {s cur nxt} : Reach s cur → step cur = .advance nxt → Reach s nxt

theorem reach_capacity {s t : State} (r : Reach s t) :
    capacity (state t) ≤ capacity (state s) := by
  induction r with
  | root => exact Nat.le_refl _
  | @next cur nxt prior next ih =>
    have h : ContextComparison.step (state cur) = .advance 0 (state nxt) := by
      rw [← step_commutes,next]
      rfl
    exact Nat.le_trans (step_capacity h) ih

theorem root_frame_bound (a b : DistinctOrder.Tree) {t : State}
    (h : Reach (.pair a b,[]) t) : t.2.length < height (projectPair a b) := by
  have hb := reach_capacity h
  have hp := height_pos (project t.1)
  have hl : height (project t.1) + t.2.length ≤ capacity (state t) := by
    simpa [state,capacity] using
      (Nat.le_max_left (height (project t.1) + t.2.length) (pendingHeight (t.2.map frame)))
  have hc : capacity (state (.pair a b,[])) = height (projectPair a b) := by
    simp [capacity,state,project,pendingHeight]
  rw [hc] at hb
  omega

theorem length_mismatch_no_descent (h : DistinctOrder.Head) (xs ys : DistinctOrder.Forest)
    (isContainer : h = .list ∨ ∃ ks, h = .context ks)
    (different : xs.length ≠ ys.length) (stk : List Frame) :
    step (.pair (.node h xs) (.node h ys),stk) = .halt (headCompare h h xs ys) := by
  apply differing_root_short_circuits
  intro he
  have he' := (LawfulEqOrd.compare_eq_iff_eq).mp he
  rcases isContainer with rfl | ⟨ks,rfl⟩
  · exact different (Int.ofNat_inj.mp (by simpa [DistinctOrder.headKey] using he'))
  · exact different (Int.ofNat_inj.mp (by simpa [DistinctOrder.headKey] using he'))

theorem keys_mismatch_no_descent (keys other : List (List UInt8)) (xs ys : DistinctOrder.Forest)
    (different : keys ≠ other) (stk : List Frame) :
    step (.pair (.node (.context keys) xs) (.node (.context other) ys),stk) =
      .halt (headCompare (.context keys) (.context other) xs ys) := by
  apply differing_root_short_circuits
  intro he
  have hl := (LawfulEqOrd.compare_eq_iff_eq).mp he
  exact different (DistinctOrder.Head.context.inj (DistinctOrder.headKey_label hl))

theorem matched_cursor_keeps_pairs (xs ys : DistinctOrder.Forest)
    (h : xs.length = ys.length) :
    take (xs,ys) = none ∨
      ∃ a b as bs, take (xs,ys) = some (.pair a b,(as,bs)) ∧ as.length = bs.length := by
  cases xs <;> cases ys
  · exact Or.inl rfl
  · simp [DistinctOrder.Forest.length] at h
  · simp [DistinctOrder.Forest.length] at h
  · rename_i a xs b ys
    exact Or.inr ⟨a,b,xs,ys,rfl,by simpa [DistinctOrder.Forest.length] using h⟩

theorem resume_pops_last (j : Job) (stk : List Frame) :
    resume ((j,empty) :: stk) = .advance (j,stk) := rfl

theorem descend_single_uses_no_frame (a b : DistinctOrder.Tree) (stk : List Frame) :
    descend (.cons a .nil,.cons b .nil) stk = .advance (.pair a b,stk) := rfl

theorem descend_pair_order (a b c d : DistinctOrder.Tree) (stk : List Frame) :
    descend (.cons a (.cons c .nil),.cons b (.cons d .nil)) stk =
      .advance (.pair a b,(.pair c d,empty) :: stk) := rfl

#print axioms matched_cursor_keeps_pairs
#print axioms descend_pair_order
#print axioms first_mismatch
#print axioms index_size_short_circuits
#print axioms root_frame_bound
#print axioms length_mismatch_no_descent
#print axioms keys_mismatch_no_descent
#print axioms step_commutes
#print axioms step_decreases
#print axioms run_exact
#print axioms builtin_exact
#print axioms index_exact
#print axioms index_identity
#print axioms differing_root_short_circuits
end Feelite.DistinctTraversal
