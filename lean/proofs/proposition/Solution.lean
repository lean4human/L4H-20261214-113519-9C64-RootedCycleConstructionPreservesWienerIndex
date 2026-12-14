import Target

open SimpleGraph
open scoped Sym2

private def leaf {k n r : ℕ} (j : Fin r) : BouquetVertex k n r := some (Sum.inr j)

theorem bouquetEdge {k n r : ℕ} (a b : BouquetVertex k n r) :
    (bouquet (k := k) (n := n) (r := r)).Adj a b ↔ a ≠ b ∧
      ((∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
        a = bouquetAt branch x ∧ b = bouquetAt branch y) ∨
        ∃ j : Fin r, (a = none ∧ b = leaf j) ∨ (a = leaf j ∧ b = none)) := by
  rw [bouquet, fromEdgeSet_adj]
  change
    ((∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
      s(a,b) = s(bouquetAt branch x,bouquetAt branch y)) ∨
      ∃ j : Fin r, s(a,b) = s(none,leaf j)) ∧ a ≠ b ↔ _
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rcases h with ⟨branch, x, y, hxy, h|h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨branch, x, y, hxy, h⟩
    · exact Or.inl ⟨branch, y, x, hxy.symm, h⟩
    · exact Or.inr ⟨j, h⟩
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    rcases h with ⟨branch, x, y, hxy, h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨branch, x, y, hxy, Or.inl h⟩
    · exact Or.inr ⟨j, h⟩

theorem bouquetAt_injective {k n r : ℕ} (branch : Fin k) :
    Function.Injective (bouquetAt (r := r) (n := n) branch) := by
  intro x y h
  simp only [bouquetAt] at h
  split at h <;> split at h
  · apply Fin.ext
    omega
  · cases h
  · cases h
  · simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have he := congrArg Fin.val h
    change x.val - 1 = y.val - 1 at he
    apply Fin.ext
    omega

def bouquetCycleHom {k n r : ℕ} (branch : Fin k) :
    cycleGraph n →g bouquet (k := k) (n := n) (r := r) where
  toFun := bouquetAt branch
  map_rel' := by
    intro x y edge
    apply (bouquetEdge _ _).mpr
    exact ⟨fun h => edge.ne (bouquetAt_injective branch h), Or.inl ⟨branch,x,y,edge,rfl,rfl⟩⟩

def projectBranch {k n r : ℕ} (hn : 0 < n) (branch : Fin k) :
    BouquetVertex k n r → Fin n
  | some (Sum.inl (j,i)) =>
      if j = branch then ⟨i.val+1, by have := i.isLt; omega⟩ else ⟨0,hn⟩
  | _ => ⟨0,hn⟩

theorem projectBranch_at {k n r : ℕ} (hn : 0 < n) (branch j : Fin k) (x : Fin n) :
    projectBranch hn branch (bouquetAt (r := r) j x) =
      if j = branch then x else ⟨0,hn⟩ := by
  by_cases hx : x.val = 0
  · have hzero : x = ⟨0,hn⟩ := Fin.ext hx
    simp [bouquetAt, projectBranch, hzero]
  · by_cases hj : j = branch
    · simp only [bouquetAt, dite_eq_right hx, projectBranch, ite_eq_left hj]
      apply Fin.ext
      change x.val - 1 + 1 = x.val
      omega
    · simp [bouquetAt, projectBranch, hx, hj]

theorem projectBranch_edge {k n r : ℕ} (hn : 0 < n) (branch : Fin k)
    {a b : BouquetVertex k n r} (edge : (bouquet (k := k) (n := n) (r := r)).Adj a b) :
    (cycleGraph n).Adj (projectBranch hn branch a) (projectBranch hn branch b) ∨
      projectBranch hn branch a = projectBranch hn branch b := by
  rcases (bouquetEdge a b).mp edge with ⟨_, ⟨j,x,y,hxy,rfl,rfl⟩ | ⟨j,h|h⟩⟩
  · simp only [projectBranch_at]
    by_cases hj : j = branch
    · exact Or.inl (by simpa [hj] using hxy)
    · simp [hj]
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inr rfl
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inr rfl

theorem bouquetAt_eq_hub {k n r : ℕ} (j : Fin k) (x : Fin n) :
    bouquetAt (r := r) j x = none ↔ x.val = 0 := by
  by_cases h : x.val = 0 <;> simp [bouquetAt, h]

def onBranch {k n r : ℕ} (j : Fin k) (v : BouquetVertex k n r) : Prop :=
  ∃ i : Fin (n-1), v = some (Sum.inl (j,i))

theorem at_onBranch {k n r : ℕ} (j : Fin k) (x : Fin n)
    (hx : x.val ≠ 0) : onBranch j (bouquetAt (r := r) j x) := by
  exact ⟨⟨x.val-1, by have := x.isLt; omega⟩, by simp [bouquetAt, hx]⟩

theorem branch_of_at {k n r : ℕ} {j j' : Fin k} {x : Fin n}
    (h : onBranch j (bouquetAt (r := r) j' x)) : j = j' := by
  obtain ⟨i,hi⟩ := h
  by_cases hx : x.val = 0
  · simp [bouquetAt, hx] at hi
  · simp only [bouquetAt, dite_eq_right hx, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hi
    exact hi.1.symm

theorem branch_exit {k n r : ℕ} {j : Fin k} {a b : BouquetVertex k n r}
    (ha : onBranch j a) (hb : ¬onBranch j b) (edge : bouquet.Adj a b) : b = none := by
  rcases (bouquetEdge a b).mp edge with ⟨_, ⟨j',x,y,_,rfl,rfl⟩ | ⟨leafIndex,h|h⟩⟩
  · obtain rfl := branch_of_at ha
    by_contra hn
    exact hb (at_onBranch _ _ (fun hy => hn ((bouquetAt_eq_hub _ _).mpr hy)))
  · obtain ⟨rfl,_⟩ := h
    obtain ⟨i,hi⟩ := ha
    cases hi
  · exact h.2

open SimpleGraph

private theorem imageBranchPoint {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (j : Fin k) :
    bouquetAt (r := r) j q =
      some (Sum.inl (j, ⟨q.val-1, by have := q.isLt; omega⟩)) := by
  simp [bouquetAt,hq]

theorem hub_survives {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) : (none : BouquetVertex k n r) ∉ bouquetRemoved q removed := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  rw [imageBranchPoint q hq] at hj
  cases hj

theorem leaf_survives {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (l : Fin r) :
    (some (Sum.inr l) : BouquetVertex k n r) ∉ bouquetRemoved q removed := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  rw [imageBranchPoint q hq] at hj
  cases hj

theorem point_survives {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (x : Fin n) :
    bouquetAt (r := r) j x ∉ bouquetRemoved q removed ↔
      j ∉ removed ∨ x ≠ q := by
  by_cases hx : x.val = 0
  · have hne : x ≠ q := fun he => hq (he ▸ hx)
    simpa [bouquetAt,hx,hne] using (hub_survives (r := r) q hq removed)
  · rw [imageBranchPoint x hx]
    constructor
    · intro h
      by_cases hj : j ∈ removed
      · exact Or.inr (fun ex => h (Finset.mem_image.mpr ⟨j,hj, by rw [← ex]; exact imageBranchPoint x hx j⟩))
      · exact Or.inl hj
    · intro h hmem
      obtain ⟨j', hjmem, heq⟩ := Finset.mem_image.mp hmem
      rw [imageBranchPoint q hq] at heq
      simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl,he⟩ := heq
      have he' := congrArg Fin.val he
      change q.val-1 = x.val-1 at he'
      exact h.elim (fun hj => hj hjmem) (fun he => he (Fin.ext (by omega)))

abbrev SurvivingPoint {k n : ℕ} (q : Fin n) (removed : Finset (Fin k)) (j : Fin k) :=
  {x : Fin n // j ∉ removed ∨ x ≠ q}

def survivingCycle {k n : ℕ} (q : Fin n) (removed : Finset (Fin k)) (j : Fin k) :
    SimpleGraph (SurvivingPoint q removed j) :=
  (cycleGraph n).induce {x | j ∉ removed ∨ x ≠ q}

def afterPoint {k n r : ℕ} {q : Fin n} (hq : q.val ≠ 0)
    {removed : Finset (Fin k)} {j : Fin k} (x : SurvivingPoint q removed j) :
    {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed} :=
  ⟨bouquetAt j x.val, (point_survives q hq removed j x.val).mpr x.property⟩

def afterHub {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed} :=
  ⟨none, hub_survives q hq removed⟩

def branchRoot {k n : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) : SurvivingPoint q removed j :=
  ⟨⟨0, by have := q.isLt; omega⟩, Or.inr (fun he => hq (congrArg Fin.val he).symm)⟩

theorem afterPoint_root {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) :
    afterPoint (r := r) hq (branchRoot q hq removed j) = afterHub q hq removed := by
  apply Subtype.ext
  simp [afterPoint, afterHub, branchRoot, bouquetAt]

def survivingCycleHom {k n r : ℕ} {q : Fin n} (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) :
    survivingCycle q removed j →g bouquetAfter (r := r) q removed where
  toFun := afterPoint hq
  map_rel' := by
    intro x y e
    change (bouquet (k := k) (n := n) (r := r)).Adj (bouquetAt j x.val) (bouquetAt j y.val)
    exact (bouquetCycleHom (r := r) j).map_rel' e

def survivingCycleEquivFull {k n : ℕ} (q : Fin n)
    (removed : Finset (Fin k)) (j : Fin k) (hj : j ∉ removed) :
    survivingCycle q removed j ≃g cycleGraph n where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Or.inl hj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

def survivingCycleEquivCut {k n : ℕ} (q : Fin n)
    (removed : Finset (Fin k)) (j : Fin k) (hj : j ∈ removed) :
    survivingCycle q removed j ≃g (cycleGraph n).induce {v : Fin n | v ≠ q} where
  toEquiv :=
    { toFun := fun v => ⟨v.val, v.property.resolve_left (fun h => h hj)⟩
      invFun := fun v => ⟨v.val, Or.inr v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private theorem branch_succ_point {k n r : ℕ} (j : Fin k) (i : Fin (n-1)) :
    bouquetAt (r := r) j (⟨i.val+1, by have := i.isLt; omega⟩ : Fin n) =
      some (Sum.inl (j,i)) := by
  simp [bouquetAt]

def afterProject {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k)
    (v : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}) :
    SurvivingPoint q removed j := by
  have hn : 0 < n := by have := q.isLt; omega
  refine ⟨projectBranch hn j v.val, ?_⟩
  obtain ⟨v,hv⟩ := v
  cases v with
  | none =>
    exact (branchRoot q hq removed j).property
  | some u =>
    cases u with
    | inr l => exact (branchRoot q hq removed j).property
    | inl p =>
      obtain ⟨j', i⟩ := p
      by_cases h : j' = j
      · subst j'
        change some (Sum.inl (j,i)) ∉ bouquetRemoved q removed at hv
        rw [← branch_succ_point j i] at hv
        have hp := (point_survives q hq removed j _).mp hv
        simpa [projectBranch] using hp
      · change j ∉ removed ∨ (if j' = j then _ else ⟨0,hn⟩) ≠ q
        rw [ite_eq_right h]
        exact (branchRoot q hq removed j).property

theorem afterProject_point {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (x : SurvivingPoint q removed j) :
    afterProject q hq removed j (afterPoint (r := r) hq x) = x := by
  apply Subtype.ext
  change projectBranch _ j (bouquetAt j x.val) = x.val
  simp [projectBranch_at]

private theorem afterProject_edge {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k)
    {a b : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (h : (bouquetAfter q removed).Adj a b) :
    (survivingCycle q removed j).Adj (afterProject q hq removed j a) (afterProject q hq removed j b) ∨
      afterProject q hq removed j a = afterProject q hq removed j b := by
  have he : bouquet.Adj a.val b.val := h
  exact (projectBranch_edge (by have := q.isLt; omega) j he).imp id Subtype.ext

private theorem projectAfterWalk {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k)
    {a b : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (w : (bouquetAfter q removed).Walk a b) :
    ∃ p : (survivingCycle q removed j).Walk (afterProject q hq removed j a)
        (afterProject q hq removed j b), p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c edge tail ih =>
    obtain ⟨p,hp⟩ := ih
    rcases afterProject_edge q hq removed j edge with next | same
    · exact ⟨.cons next p, Nat.succ_le_succ hp⟩
    · exact ⟨p.copy same.symm rfl, by simpa [Walk.length_copy] using hp.trans (Nat.le_succ _)⟩

theorem sameBranchAfterDist {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k)
    (x y : SurvivingPoint q removed j) (hr : (survivingCycle q removed j).Reachable x y) :
    (bouquetAfter (r := r) q removed).dist (afterPoint hq x) (afterPoint hq y) =
      (survivingCycle q removed j).dist x y := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  let f := survivingCycleHom (r := r) hq removed j
  have hreach : (bouquetAfter (r := r) q removed).Reachable (afterPoint hq x) (afterPoint hq y) :=
    ⟨p.map f⟩
  obtain ⟨w,hw⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨v,hv⟩ := projectAfterWalk q hq removed j w
  apply le_antisymm
  · have hu := (bouquetAfter (r := r) q removed).dist_le (p.map f)
    rw [Walk.length_map, hp] at hu
    exact hu
  · have hl := ((survivingCycle q removed j).dist_le v).trans (hv.trans_eq hw)
    simpa only [afterProject_point] using hl

def afterLeaf {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (l : Fin r) :
    {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed} :=
  ⟨some (Sum.inr l), leaf_survives q hq removed l⟩

theorem after_hub_adj_leaf {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (l : Fin r) :
    (bouquetAfter q removed).Adj (afterHub q hq removed) (afterLeaf q hq removed l) := by
  change (bouquet (k := k) (n := n) (r := r)).Adj none (some (Sum.inr l))
  exact (bouquetEdge _ _).mpr ⟨by simp, Or.inr ⟨l, Or.inl ⟨rfl,rfl⟩⟩⟩

theorem everySurvivingVertex {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (v : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}) :
    v = afterHub q hq removed ∨ (∃ l, v = afterLeaf q hq removed l) ∨
      ∃ (j : Fin k) (x : SurvivingPoint q removed j), x.val.val ≠ 0 ∧ v = afterPoint hq x := by
  obtain ⟨v,hv⟩ := v
  cases v with
  | none => exact Or.inl rfl
  | some v =>
    cases v with
    | inr l => exact Or.inr (Or.inl ⟨l,rfl⟩)
    | inl p =>
      obtain ⟨j,i⟩ := p
      let x : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
      have he : bouquetAt (r := r) j x = some (Sum.inl (j,i)) := branch_succ_point j i
      have hx := (point_survives q hq removed j x).mp (he.symm ▸ hv)
      exact Or.inr (Or.inr ⟨j,⟨x,hx⟩,by simp [x], Subtype.ext he.symm⟩)

theorem afterConnected {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (hc : ∀ j, (survivingCycle q removed j).Connected) :
    (bouquetAfter (r := r) q removed).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨afterHub q hq removed, fun v => ?_⟩
  rcases everySurvivingVertex q hq removed v with rfl | ⟨l,rfl⟩ | ⟨j,x,_,rfl⟩
  · exact ⟨.nil⟩
  · exact ⟨(after_hub_adj_leaf q hq removed l).toWalk⟩
  · obtain ⟨p⟩ := hc j (branchRoot q hq removed j) x
    let f := survivingCycleHom (r := r) hq removed j
    have hh : f (branchRoot q hq removed j) = afterHub q hq removed :=
      afterPoint_root q hq removed j
    exact ⟨(p.map f).copy hh rfl⟩

private theorem splitAfterWalk {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k)
    {a b : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (p : (bouquetAfter q removed).Walk a b)
    (ha : onBranch j a.val) (hb : ¬onBranch j b.val) :
    ∃ w : (bouquetAfter q removed).Walk a (afterHub q hq removed),
      ∃ w' : (bouquetAfter q removed).Walk (afterHub q hq removed) b,
        w.length + w'.length = p.length := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b edge tail ih =>
    by_cases hc : onBranch j c.val
    · obtain ⟨w,w',hw⟩ := ih hc hb
      exact ⟨.cons edge w, w', by simp only [Walk.length_cons]; omega⟩
    · have he : c = afterHub q hq removed := Subtype.ext (branch_exit ha hc edge)
      subst c
      exact ⟨edge.toWalk, tail, by simp [Nat.add_comm]⟩

private theorem after_point_onBranch {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (x : SurvivingPoint q removed j)
    (hx : x.val.val ≠ 0) :
    onBranch j (afterPoint (r := r) hq x).val :=
  at_onBranch j x.val hx

theorem differentBranchAfterDist {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j j' : Fin k) (hj : j ≠ j')
    (x : SurvivingPoint q removed j) (y : SurvivingPoint q removed j') (hx : x.val.val ≠ 0)
    (conn : ∀ l, (survivingCycle q removed l).Connected) :
    (bouquetAfter (r := r) q removed).dist (afterPoint hq x) (afterPoint hq y) =
      (survivingCycle q removed j).dist x (branchRoot q hq removed j) +
        (survivingCycle q removed j').dist (branchRoot q hq removed j') y := by
  let G := bouquetAfter (r := r) q removed
  let a := afterPoint (r := r) hq x
  let b := afterPoint (r := r) hq y
  let hub := afterHub (r := r) q hq removed
  have hc : G.Connected := afterConnected q hq removed conn
  have ha : onBranch j a.val := after_point_onBranch q hq removed j x hx
  have hb : ¬ onBranch j b.val := fun hh => hj (branch_of_at hh)
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨l,l',hlen⟩ := splitAfterWalk q hq removed j w ha hb
  have hL := G.dist_le l
  have hR := G.dist_le l'
  have hdL : G.dist a hub = (survivingCycle q removed j).dist x (branchRoot q hq removed j) := by
    simpa only [afterPoint_root] using
      sameBranchAfterDist (r := r) q hq removed j x (branchRoot q hq removed j) (conn j _ _)
  have hdR : G.dist hub b = (survivingCycle q removed j').dist (branchRoot q hq removed j') y := by
    simpa only [afterPoint_root] using
      sameBranchAfterDist (r := r) q hq removed j' (branchRoot q hq removed j') y (conn j' _ _)
  rw [← hdL, ← hdR]
  apply le_antisymm (hc.dist_triangle)
  have hsum : G.dist a hub + G.dist hub b ≤ l.length + l'.length := Nat.add_le_add hL hR
  exact hsum.trans_eq (hlen.trans hw)

theorem after_leaf_neighbor {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (l : Fin r)
    {v : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (h : (bouquetAfter q removed).Adj (afterLeaf q hq removed l) v) :
    v = afterHub q hq removed := by
  apply Subtype.ext
  change v.val = none
  have he : bouquet.Adj (some (Sum.inr l)) v.val := h
  rcases (bouquetEdge _ _).mp he with ⟨_, ⟨j,x,y,_,hx,_⟩ | ⟨j,h|h⟩⟩
  · by_cases hz : x.val = 0 <;> simp [bouquetAt,hz] at hx
  · exact False.elim (Option.some_ne_none _ h.1)
  · exact h.2

theorem afterLeafDist {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (l : Fin r)
    (v : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed})
    (hne : afterLeaf q hq removed l ≠ v)
    (hc : (bouquetAfter (r := r) q removed).Connected) :
    (bouquetAfter q removed).dist (afterLeaf q hq removed l) v =
      1 + (bouquetAfter q removed).dist (afterHub q hq removed) v := by
  let G := bouquetAfter (r := r) q removed
  let hub := afterHub (r := r) q hq removed
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist (afterLeaf q hq removed l) v
  have hf : G.dist (afterLeaf q hq removed l) hub = 1 :=
    dist_eq_one_iff_adj.mpr (after_hub_adj_leaf q hq removed l).symm
  apply le_antisymm
  · rw [← hf]
    exact hc.dist_triangle
  · cases p with
    | nil => exact False.elim (hne rfl)
    | cons h rest =>
      obtain rfl := after_leaf_neighbor q hq removed l h
      have hm := G.dist_le rest
      rw [Walk.length_cons] at hp
      exact (Nat.add_le_add_left hm 1).trans_eq ((Nat.add_comm _ _).trans hp)

open SimpleGraph

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) : SimpleGraph {v : Fin n // v ∉ removed} := G.induce {v | v ∉ removed}
noncomputable def nCycleRootTransmission (n : ℕ) (v : Fin n) : ℕ := ∑ w, (cycleGraph n).dist v w

private theorem certifiedDistances {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : V → V → ℕ)
    (zero : ∀ u v, d u v = 0 ↔ u = v)
    (step : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (descend : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d u w = d v w + 1) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have lower : ∀ {u v} (p : G.Walk u v) (w : V), d u w ≤ p.length + d v w := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v x edge tail ih =>
      intro w
      have h := step u v w edge
      have ht := ih w
      simp only [Walk.length_cons]
      omega
  have upper (u w : V) : ∃ p : G.Walk u w, p.length = d u w := by
    generalize he : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp he
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      have hne : u ≠ w := by
        rintro rfl
        have := (zero u u).mpr rfl
        omega
      obtain ⟨v, edge, h⟩ := descend u w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have conn : G.Connected := ⟨fun u w => by
    obtain ⟨p, _⟩ := upper u w
    exact ⟨p⟩⟩
  refine ⟨conn, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper u w
    rw [← hp]
    exact G.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    simpa [hp, (zero w w).mpr rfl] using lower p w

private def lineDistance {n : ℕ} (u v : Fin n) : ℕ :=
  max u.val v.val - min u.val v.val

theorem pathDistance_eq {n : ℕ} (hn : 0 < n) (u v : Fin n) :
    (pathGraph n).dist u v = lineDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (certifiedDistances (pathGraph n) lineDistance ?_ ?_ ?_).2 u v
  · intro a b
    simp only [lineDistance, Fin.ext_iff]
    omega
  · intro a b c h
    rw [pathGraph_adj] at h
    simp only [lineDistance]
    omega
  · intro a c h
    have hnEq : a.val ≠ c.val := fun hEq => h (Fin.ext hEq)
    by_cases hlt : a.val < c.val
    · let b : Fin n := ⟨a.val + 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
      change max a.val c.val - min a.val c.val =
        max (a.val+1) c.val - min (a.val+1) c.val + 1
      omega
    · let b : Fin n := ⟨a.val - 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inr ?_), ?_⟩
      · change a.val - 1 + 1 = a.val
        omega
      · change max a.val c.val - min a.val c.val =
          max (a.val-1) c.val - min (a.val-1) c.val + 1
        omega

private def circleDistance {n : ℕ} (u v : Fin n) : ℕ :=
  min (lineDistance u v) (n - lineDistance u v)

private theorem cycleAdj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro (h|h)
    · by_cases huv : v.val ≤ u.val
      · rw [show n - v.val + u.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show u.val - v.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · by_cases huv : u.val ≤ v.val
      · rw [show n - u.val + v.val = n + (v.val - u.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show v.val - u.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  · intro h
    rcases h with h|h|h|h
    · right
      rw [show n - u.val + v.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · right
      rw [show n - u.val + v.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)

theorem cycleDistance_eq {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = circleDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine (certifiedDistances (cycleGraph n) circleDistance ?_ ?_ ?_).2 u v
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [circleDistance, lineDistance, Fin.ext_iff]
    omega
  · intro a b c edge
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    rw [cycleAdj hn] at edge
    simp only [circleDistance, lineDistance]
    omega
  · intro a c hne
    have hval : a.val ≠ c.val := fun h => hne (Fin.ext h)
    have ha := a.isLt
    have hc := c.isLt
    by_cases hf : (c.val + n - a.val) % n ≤ (a.val + n - c.val) % n
    · by_cases hwrap : a.val + 1 = n
      · let b : Fin n := ⟨0, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hwrap⟩))), ?_⟩
        rw [show (c.val + n - a.val) % n = c.val + 1 by
          rw [show c.val + n - a.val = c.val + 1 by omega, Nat.mod_eq_of_lt (by omega)],
          show (a.val + n - c.val) % n = a.val - c.val by
          rw [show a.val + n - c.val = n + (a.val - c.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max 0 c.val - min 0 c.val) (n - (max 0 c.val - min 0 c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val+1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inl rfl), ?_⟩
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (a.val+1) c.val - min (a.val+1) c.val)
            (n - (max (a.val+1) c.val - min (a.val+1) c.val)) + 1
        by_cases hac : a.val < c.val
        · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
            Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
          omega
        · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
            Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
          omega
    · by_cases hwrap : a.val = 0
      · let b : Fin n := ⟨n-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hwrap, by change n-1+1=n; omega⟩))), ?_⟩
        rw [show c.val + n - a.val = n + c.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (n-1) c.val - min (n-1) c.val)
            (n - (max (n-1) c.val - min (n-1) c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inl ?_)), ?_⟩
        · change a.val-1+1 = a.val
          omega
        · change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
            min (max (a.val-1) c.val - min (a.val-1) c.val)
              (n - (max (a.val-1) c.val - min (a.val-1) c.val)) + 1
          by_cases hac : a.val < c.val
          · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
              Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
            omega
          · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
              Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
            omega

private def deletionLabel {n : ℕ} (gone : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if gone.val + 1 + i.val < n then gone.val + 1 + i.val
    else gone.val + 1 + i.val - n, by
    have hg := gone.isLt
    have hi := i.isLt
    split <;> omega⟩

private theorem deletionLabel_ne {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    deletionLabel gone i ≠ gone := by
  intro h
  have he := congrArg Fin.val h
  have hg := gone.isLt
  have hi := i.isLt
  simp only [deletionLabel] at he
  split at he <;> omega

private def deletionEmbedding {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    {v : Fin n // v ∉ ({gone} : Finset (Fin n))} :=
  ⟨deletionLabel gone i, by simpa using deletionLabel_ne gone i⟩

private theorem deletionEmbedding_bijective {n : ℕ} (gone : Fin n) :
    Function.Bijective (deletionEmbedding gone) := by
  have hg := gone.isLt
  constructor
  · intro i j h
    have he := congrArg (fun x => (Subtype.val x).val) h
    have hi := i.isLt
    have hj := j.isLt
    simp only [deletionEmbedding, deletionLabel] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  · intro v
    have hv := v.val.isLt
    have hne : v.val.val ≠ gone.val := fun h => v.property (by simpa using Fin.ext h)
    by_cases h : gone.val < v.val.val
    · refine ⟨⟨v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega
    · refine ⟨⟨n + v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega

noncomputable def pathDeletionIso {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) :
    pathGraph (n-1) ≃g deleteVertices (cycleGraph n) {gone} where
  toEquiv := Equiv.ofBijective (deletionEmbedding gone) (deletionEmbedding_bijective gone)
  map_rel_iff' := by
    intro i j
    change (cycleGraph n).Adj (deletionLabel gone i) (deletionLabel gone j) ↔
      (pathGraph (n-1)).Adj i j
    rw [cycleAdj (by omega), pathGraph_adj]
    have hi := i.isLt
    have hj := j.isLt
    have hg := gone.isLt
    simp only [deletionLabel]
    split <;> split <;> omega

theorem deletionDistance_to_cut {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) (i : Fin (n-1)) :
    (cycleGraph n).dist ((pathDeletionIso hn gone) i).val gone =
      min (i.val + 1) (n - (i.val + 1)) := by
  change (cycleGraph n).dist (deletionLabel gone i) gone = _
  rw [cycleDistance_eq (by omega)]
  have hi := i.isLt
  have hg := gone.isLt
  simp only [circleDistance, lineDistance, deletionLabel]
  split <;> omega

private theorem twiceLineSum (n j : ℕ) (hj : j < n) :
    2 * (∑ i ∈ Finset.range n, (max j i - min j i)) =
      j * (j + 1) + (n-j-1) * (n-j) := by
  let k := n-j-1
  have hn : j + 1 + k = n := by dsimp [k]; omega
  have hleft : (∑ i ∈ Finset.range (j+1), (max j i - min j i)) =
      ∑ i ∈ Finset.range (j+1), i := by
    rw [← Finset.sum_range_reflect (fun x : ℕ => x) (j+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have hright : (∑ i ∈ Finset.range k, (max j (j+1+i) - min j (j+1+i))) =
      ∑ i ∈ Finset.range (k+1), i := by
    calc
      _ = ∑ i ∈ Finset.range k, (i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        omega
      _ = _ := by
        rw [show k+1 = 1+k by omega, Finset.sum_range_add]
        simp [Nat.add_comm]
  have sum_eq : (∑ i ∈ Finset.range n, (max j i - min j i)) =
      (∑ i ∈ Finset.range (j+1), i) + (∑ i ∈ Finset.range (k+1), i) := by
    rw [← hn, Finset.sum_range_add, hleft, hright]
  have h1 := Finset.sum_range_id_mul_two (j+1)
  have h2 := Finset.sum_range_id_mul_two (k+1)
  simp only [Nat.add_sub_cancel] at h1 h2
  rw [sum_eq, Nat.mul_add, Nat.mul_comm 2 _, h1, Nat.mul_comm 2 _, h2]
  rw [Nat.mul_comm (j+1) j, Nat.mul_comm (k+1) k]
  rw [show k + 1 = n-j by dsimp [k]; omega]

theorem twicePathTransmission {n : ℕ} (j : Fin n) :
    2 * (∑ i, (pathGraph n).dist j i) =
       j.val * (j.val+1) + (n-j.val-1) * (n-j.val) := by
  have hj := j.isLt
  simp_rw [pathDistance_eq (show 0 < n by omega), lineDistance]
  rw [Fin.sum_univ_eq_sum_range (fun i => max j.val i - min j.val i)]
  exact twiceLineSum n j.val hj

private theorem sumLineLast (m : ℕ) :
    (∑ i : Fin m, (m - i.val)) = (m+1).choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => m - i)]
  have hs := twiceLineSum (m+1) m (by omega)
  have h : (∑ i ∈ Finset.range (m+1), (max m i - min m i)) =
      ∑ i ∈ Finset.range m, (m - i) := by
    rw [Finset.sum_range_succ]
    simp
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [h] at hs
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hs
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_comm]
  omega

private theorem lineWiener (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, lineDistance i j) = 2 * (m+1).choose 3 := by
  induction m with
  | zero => simp [Nat.choose]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := m) (fun j => lineDistance (Fin.castSucc _) j)]
    rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc (fun j => lineDistance (Fin.last m) j)]
    have hp : ∀ i j : Fin m, lineDistance i.castSucc j.castSucc = lineDistance i j := fun _ _ => rfl
    have hr : ∀ i : Fin m, lineDistance i.castSucc (Fin.last m) = m - i.val := by
      intro i
      change max i.val m - min i.val m = m - i.val
      have hi := i.isLt
      omega
    have hl : ∀ j : Fin m, lineDistance (Fin.last m) j.castSucc = m - j.val := by
      intro j
      change max m j.val - min m j.val = m - j.val
      have hj := j.isLt
      omega
    have hd : lineDistance (Fin.last m) (Fin.last m) = 0 := by simp [lineDistance]
    simp only [hp, hr, hl, hd, ih, sumLineLast, Nat.add_zero]
    have hc : (m+1+1).choose 3 = (m+1).choose 2 + (m+1).choose 3 :=
      Nat.choose_succ_succ' (m+1) 2
    rw [hc]
    omega

theorem pathWiener {n : ℕ} (hn : 0 < n) :
    doubledWiener (pathGraph n) = 2 * (n+1).choose 3 := by
  simp only [doubledWiener, pathDistance_eq hn]
  exact lineWiener n

private theorem sumCycleLabels (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (2*k-1), min (i+1) (2*k-(i+1))) = k^2 := by
  have hsplit : 2*k-1 = k+(k-1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range k, min (i+1) (2*k-(i+1))) =
      ∑ i ∈ Finset.range k, (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have hright : (∑ i ∈ Finset.range (k-1), min (k+i+1) (2*k-(k+i+1))) =
      ∑ i ∈ Finset.range (k-1), (i+1) := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => i+1) (k-1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [hleft, hright]
  have replaceSum (m : ℕ) : (∑ i ∈ Finset.range m, (i+1)) =
      ∑ i ∈ Finset.range (m+1), i := by
    rw [show m+1 = 1+m by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  rw [replaceSum k, replaceSum (k-1), show k-1+1 = k by omega]
  have h1 := Finset.sum_range_id_mul_two (k+1)
  have h2 := Finset.sum_range_id_mul_two k
  have hpoly : (k+1) * k + k * (k-1) = 2*k^2 := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [Nat.add_sub_cancel] at h1
  omega

theorem isoDistance {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (conn : G.Connected) (u v : V) :
    G.dist u v = H.dist (e u) (e v) := by
  have mappedDistanceBound {a b : V} :
      H.dist (e a) (e b) ≤ G.dist a b := by
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist a b
    simpa [hp] using (H.dist_le (p.map e.toHom))
  have backward {a b : W} :
      G.dist (e.symm a) (e.symm b) ≤ H.dist a b := by
    obtain ⟨p, hp⟩ := (e.connected_iff.mp conn).exists_walk_length_eq_dist a b
    simpa [hp] using (G.dist_le (p.map e.symm.toHom))
  exact le_antisymm (by simpa using (backward (a := e u) (b := e v))) mappedDistanceBound

theorem cycleRootSum (k : ℕ) (hk : 2 ≤ k) (root : Fin (2*k)) :
    nCycleRootTransmission (2*k) root = k^2 := by
  have hn : 4 ≤ 2*k := by omega
  let e := (pathDeletionIso hn root).toEquiv
  have hsum : (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist (e i).val root) =
      ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
        (cycleGraph (2*k)).dist w.val root :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hmissing :
      (∑ w : Fin (2*k), (cycleGraph (2*k)).dist w root) =
        ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
          (cycleGraph (2*k)).dist w.val root := by
    let equiv : Option {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))} ≃ Fin (2*k) :=
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)).trans
        (Equiv.optionSubtypeNe root)
    have hs := Fintype.sum_equiv equiv
      (fun w => (cycleGraph (2*k)).dist (equiv w) root)
      (fun w => (cycleGraph (2*k)).dist w root) (fun _ => rfl)
    rw [← hs, Fintype.sum_option]
    simp [equiv]
  unfold nCycleRootTransmission
  simp_rw [SimpleGraph.dist_comm (u := root)]
  rw [hmissing, ← hsum]
  change (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist ((pathDeletionIso hn root) i).val root) = _
  simp_rw [deletionDistance_to_cut hn]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (i+1) (2*k-(i+1)))]
  exact sumCycleLabels k (by omega)

theorem pathAfterFormula {n : ℕ} (hn : 4 ≤ n) (root gone : Fin n) (distinct : root ≠ gone) :
    2 * (∑ v, (deleteVertices (cycleGraph n) {gone}).dist
      ⟨root, by simpa using distinct⟩ v) =
      let b := (cycleGraph n).dist root gone
      b*(b-1)+(n-b-1)*(n-b) := by
  let e := pathDeletionIso hn gone
  let r : {v : Fin n // v ∉ ({gone} : Finset (Fin n))} :=
    ⟨root, by simpa using distinct⟩
  let index := e.symm r
  have he : e index = r := e.apply_symm_apply r
  have conn : (pathGraph (n-1)).Connected := connected_pathGraph.mpr (by omega)
  have hsum : (∑ i, (pathGraph (n-1)).dist index i) =
      ∑ v, (deleteVertices (cycleGraph n) {gone}).dist r v := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    change _ = (deleteVertices (cycleGraph n) {gone}).dist r (e i)
    rw [← he]
    exact isoDistance e conn index i
  have hb := deletionDistance_to_cut hn gone index
  change (cycleGraph n).dist (e index).val gone = _ at hb
  rw [he] at hb
  change (cycleGraph n).dist root gone = _ at hb
  change 2 * (∑ v, (deleteVertices (cycleGraph n) {gone}).dist r v) =
    (cycleGraph n).dist root gone * ((cycleGraph n).dist root gone-1) +
      (n-(cycleGraph n).dist root gone-1)*(n-(cycleGraph n).dist root gone)
  rw [← hsum, twicePathTransmission, hb]
  have hi := index.isLt
  by_cases h : index.val + 1 ≤ n - (index.val+1)
  · rw [min_eq_left h]
    rw [Nat.add_sub_cancel, show n - (index.val+1) = n-1-index.val by omega, Nat.mul_comm index.val]
  · rw [min_eq_right (by omega)]
    have h1 : n - (n - (index.val+1)) = index.val+1 := by omega
    have h2 : n - (index.val+1) = n-1-index.val := by omega
    have h3 : index.val+1-1 = index.val := by omega
    rw [h1, h2, h3]
    ac_rfl

theorem afterWiener {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) :
    doubledWiener (deleteVertices (cycleGraph n) {gone}) = 2 * n.choose 3 := by
  let e := pathDeletionIso hn gone
  have conn : (pathGraph (n-1)).Connected := connected_pathGraph.mpr (by omega)
  have hs : doubledWiener (pathGraph (n-1)) = doubledWiener (deleteVertices (cycleGraph n) {gone}) := by
    unfold doubledWiener
    exact Fintype.sum_equiv e.toEquiv _ _ fun v =>
      Fintype.sum_equiv e.toEquiv _ _ fun w => isoDistance e conn v w
  rw [← hs, pathWiener (by omega), show n-1+1=n by omega]


theorem distance_zero_of_small {n : ℕ} (hn : 3 ≤ n) (b : Fin n) (hb : 2*b.val ≤ n) :
    (cycleGraph n).dist ⟨0,by omega⟩ b = b.val := by
  rw [cycleDistance_eq hn]
  simp only [circleDistance, lineDistance, max_eq_right (Nat.zero_le _), min_eq_left (Nat.zero_le _),
    Nat.sub_zero]
  exact min_eq_left (by omega)

open SimpleGraph

def BranchMetrics.singletonCutIso {n : ℕ} (b : Fin n) :
    (cycleGraph n).induce {w : Fin n | w ≠ b} ≃g deleteVertices (cycleGraph n) {b} where
  toEquiv := Equiv.subtypeEquivRight (fun _ => Finset.mem_singleton.not.symm)
  map_rel_iff' := Iff.rfl

theorem BranchMetrics.connected {k n : ℕ} (hn : 4 ≤ n) (q : Fin n)
    (removed : Finset (Fin k)) (j : Fin k) :
    (survivingCycle q removed j).Connected := by
  by_cases hj : j ∈ removed
  · let e : survivingCycle q removed j ≃g deleteVertices (cycleGraph n) {q} := (survivingCycleEquivCut q removed j hj).trans (singletonCutIso q)
    let path := pathDeletionIso hn q
    exact e.connected_iff.mpr (path.connected_iff.mp (connected_pathGraph.mpr (by omega)))
  · exact (survivingCycleEquivFull q removed j hj).connected_iff.mpr
      { preconnected := preconnected_cycleGraph, nonempty := ⟨q⟩ }

theorem BranchMetrics.sumDistIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (conn : G.Connected) (v : V) :
    (∑ w, G.dist v w) = ∑ w, H.dist (e v) w :=
  Fintype.sum_equiv e.toEquiv _ _ (isoDistance e conn v)

theorem BranchMetrics.wienerIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (conn : G.Connected) :
    doubledWiener G = doubledWiener H :=
  Fintype.sum_equiv e.toEquiv _ _ (sumDistIso e conn)

theorem BranchMetrics.transmission {k q₀ : ℕ} (hn : 2 ≤ q₀)
    (q : Fin (2*q₀)) (hq : q.val ≠ 0) (removed : Finset (Fin k)) (j : Fin k)
    (hsmall : 2*q.val ≤ 2*q₀)
    (hbal : q.val*(q.val-1)+(2*q₀-q.val-1)*(2*q₀-q.val) = 2*q₀^2) :
    (∑ w, (survivingCycle q removed j).dist (branchRoot q hq removed j) w) = q₀^2 := by
  have hn' : 4 ≤ 2*q₀ := by omega
  have hc := connected hn' q removed j
  by_cases hj : j ∈ removed
  · let e : survivingCycle q removed j ≃g deleteVertices (cycleGraph (2*q₀)) {q} :=
      (survivingCycleEquivCut q removed j hj).trans (singletonCutIso q)
    rw [sumDistIso e hc]
    have hne : (⟨0,by omega⟩ : Fin (2*q₀)) ≠ q :=
      fun he => hq (congrArg Fin.val he).symm
    have h := pathAfterFormula hn' (⟨0,by omega⟩ : Fin (2*q₀)) q hne
    rw [distance_zero_of_small (by omega) q hsmall, hbal] at h
    change 2 * (∑ w, (deleteVertices (cycleGraph (2*q₀)) {q}).dist
      (e (branchRoot q hq removed j)) w) = 2*q₀^2 at h
    omega
  · let e := survivingCycleEquivFull q removed j hj
    exact (sumDistIso e hc _).trans (cycleRootSum q₀ hn _)

theorem BranchMetrics.wiener {k q₀ : ℕ} (hn : 2 ≤ q₀)
    (q : Fin (2*q₀)) (removed : Finset (Fin k)) (j : Fin k) :
    doubledWiener (survivingCycle q removed j) =
      if j ∈ removed then 2*(2*q₀).choose 3 else (2*q₀)*q₀^2 := by
  have hn' : 4 ≤ 2*q₀ := by omega
  have hc := connected hn' q removed j
  by_cases hj : j ∈ removed
  · let e : survivingCycle q removed j ≃g deleteVertices (cycleGraph (2*q₀)) {q} :=
      (survivingCycleEquivCut q removed j hj).trans (singletonCutIso q)
    rw [ite_eq_left hj, wienerIso e hc, afterWiener hn']
  · let e := survivingCycleEquivFull q removed j hj
    rw [ite_eq_right hj, wienerIso e hc]
    change (∑ v, nCycleRootTransmission (2*q₀) v) = _
    simp [cycleRootSum q₀ hn]

open SimpleGraph

abbrev NonrootPoint {k n : ℕ} (q : Fin n) (removed : Finset (Fin k)) (j : Fin k) :=
  {x : SurvivingPoint q removed j // x.val.val ≠ 0}

abbrev AfterIndex {k n : ℕ} (q : Fin n) (removed : Finset (Fin k)) (r : ℕ) :=
  Option ((Σ j, NonrootPoint q removed j) ⊕ Fin r)

def indexedAfter {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) :
    AfterIndex q removed r → {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}
  | none => afterHub q hq removed
  | some (.inl p) => afterPoint hq p.2.val
  | some (.inr l) => afterLeaf q hq removed l

private theorem afterPoint_val {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (x : NonrootPoint q removed j) :
    ∃ i : Fin (n-1), (afterPoint (r := r) hq x.val).val = some (Sum.inl (j,i)) := by
  unfold afterPoint
  exact ⟨⟨x.val.val.val-1, by have := x.val.val.isLt; omega⟩, by simp [bouquetAt,x.property]⟩

theorem indexedAfter_bijective {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) : Function.Bijective (indexedAfter (r := r) q hq removed) := by
  constructor
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        cases b with
        | inl p =>
          obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed p.1 p.2
          have h := congrArg Subtype.val hab
          change none = (afterPoint hq p.2.val).val at h
          simp [hi] at h
        | inr l =>
          have h := congrArg Subtype.val hab
          change none = some (Sum.inr l) at h
          cases h
    | some a =>
      cases b with
      | none =>
        cases a with
        | inl p =>
          obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed p.1 p.2
          have h := congrArg Subtype.val hab
          change (afterPoint hq p.2.val).val = none at h
          simp [hi] at h
        | inr l =>
          have h := congrArg Subtype.val hab
          change some (Sum.inr l) = none at h
          cases h
      | some b =>
        cases a with
        | inl p =>
          cases b with
          | inl p' =>
            obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed p.1 p.2
            obtain ⟨i',hi'⟩ := afterPoint_val (r := r) q hq removed p'.1 p'.2
            have he := congrArg Subtype.val hab
            change (afterPoint hq p.2.val).val = (afterPoint hq p'.2.val).val at he
            rw [hi,hi'] at he
            simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
            obtain ⟨j,x⟩ := p
            obtain ⟨j',x'⟩ := p'
            change j = j' ∧ _ at he
            obtain rfl := he.1
            have e : x = x' := by
              apply Subtype.ext
              apply Subtype.ext
              exact bouquetAt_injective (r := r) j (congrArg Subtype.val hab)
            cases e
            rfl
          | inr l =>
            obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed p.1 p.2
            have h := congrArg Subtype.val hab
            change (afterPoint hq p.2.val).val = some (Sum.inr l) at h
            simp [hi] at h
        | inr l =>
          cases b with
          | inl p =>
            obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed p.1 p.2
            have h := congrArg Subtype.val hab
            change some (Sum.inr l) = (afterPoint hq p.2.val).val at h
            simp [hi] at h
          | inr l' =>
            have h := congrArg Subtype.val hab
            change some (Sum.inr l) = some (Sum.inr l') at h
            simpa using h
  · intro v
    rcases everySurvivingVertex q hq removed v with rfl | ⟨l,rfl⟩ | ⟨j,x,hx,rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inr l), rfl⟩
    · exact ⟨some (.inl ⟨j,⟨x,hx⟩⟩), rfl⟩

private theorem afterSum {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (f : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed} → ℤ) :
    (∑ v, f v) = f (afterHub q hq removed) +
      (∑ j : Fin k, ∑ x : NonrootPoint q removed j, f (afterPoint hq x.val)) +
      ∑ l : Fin r, f (afterLeaf q hq removed l) := by
  classical
  let e := Equiv.ofBijective (indexedAfter (r := r) q hq removed)
    (indexedAfter_bijective q hq removed)
  have hs : (∑ a : AfterIndex q removed r, f (indexedAfter q hq removed a)) = ∑ v, f v :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← hs, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma]
  change _ + (_ + _) = _ + _ + _
  ac_rfl

private theorem branchSum {k n : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (f : SurvivingPoint q removed j → ℤ) :
    (∑ v, f v) = f (branchRoot q hq removed j) + ∑ x : NonrootPoint q removed j, f x.val := by
  classical
  let o := branchRoot q hq removed j
  rw [Fintype.sum_eq_add_sum_subtype_ne f o]
  congr 1
  let e : {v : SurvivingPoint q removed j // v ≠ o} ≃ NonrootPoint q removed j :=
    Equiv.subtypeEquivRight fun v => by
      constructor
      · intro h hz
        exact h (Subtype.ext (Fin.ext hz))
      · intro h he
        exact h (congrArg (fun x => x.val.val) he)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem diagonalAdjustment {k : ℕ} (i : Fin k) (f g : Fin k → ℤ) :
    (∑ j, if i = j then f j else g j) = f i + (∑ j, g j) - g i := by
  have he (j : Fin k) : (if i = j then f j else g j) =
      (if i = j then f j - g j else 0) + g j := by
    split <;> simp_all
  simp_rw [he, Finset.sum_add_distrib]
  rw [Fintype.sum_ite_eq]
  ring

theorem afterWienerFromBranches {k n r s : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (hc : ∀ j, (survivingCycle q removed j).Connected)
    (hs : ∀ j, (∑ x, (survivingCycle q removed j).dist (branchRoot q hq removed j) x) = s) :
    let V := ∑ j : Fin k, (Fintype.card (NonrootPoint q removed j) : ℤ)
    let W := ∑ j : Fin k, (doubledWiener (survivingCycle q removed j) : ℤ)
    (doubledWiener (bouquetAfter (r := r) q removed) : ℤ) =
      W + 2*s*((k : ℤ)-1)*V + 2*r + 2*r*(k*s+V) + 2*r*((r : ℤ)-1) := by
  classical
  let G := bouquetAfter (r := r) q removed
  let o := afterHub (r := r) q hq removed
  let P (j : Fin k) := NonrootPoint q removed j
  let C := survivingCycle q removed
  let root := branchRoot q hq removed
  let A (j : Fin k) (x : P j) := afterPoint (r := r) hq x.val
  let L := afterLeaf (r := r) q hq removed
  let M (j : Fin k) : ℤ := Fintype.card (P j)
  let d (j : Fin k) (x : P j) : ℤ := (C j).dist (root j) x.val
  let V := ∑ j, M j
  have conn : G.Connected := afterConnected q hq removed hc
  have hS (j : Fin k) :
      (∑ x, ((C j).dist (root j) x : ℤ)) = s := by
    exact_mod_cast hs j
  have hD (j : Fin k) : (∑ x : P j, d j x) = s := by
    have he := hS j
    rw [branchSum q hq removed j] at he
    simpa [root,d,P,C] using he
  have hA (j : Fin k) (x : P j) : (G.dist o (A j x) : ℤ) = d j x := by
    have he := sameBranchAfterDist (r := r) q hq removed j (root j) x.val (hc j _ _)
    have ho : afterPoint (r := r) hq (root j) = o := afterPoint_root q hq removed j
    rw [ho] at he
    exact congrArg (fun m : ℕ => (m : ℤ)) he
  have hA' (j : Fin k) (x : P j) : (G.dist (A j x) o : ℤ) = d j x := by
    rw [SimpleGraph.dist_comm,hA]
  have hAL (l : Fin r) (j : Fin k) (x : P j) :
      (G.dist (L l) (A j x) : ℤ) = 1+d j x := by
    have hne : L l ≠ A j x := by
      obtain ⟨i,hi⟩ := afterPoint_val (r := r) q hq removed j x
      intro he
      have he' := congrArg Subtype.val he
      change some (Sum.inr l) = (afterPoint hq x.val).val at he'
      rw [hi] at he'
      cases he'
    have he := afterLeafDist q hq removed l (A j x) hne conn
    exact (by exact_mod_cast he : (G.dist (L l) (A j x) : ℤ) = 1 + G.dist o (A j x)) |>.trans
      (congrArg (1+·) (hA j x))
  have hAL' (l : Fin r) (j : Fin k) (x : P j) :
      (G.dist (A j x) (L l) : ℤ) = 1+d j x := by
    rw [SimpleGraph.dist_comm,hAL]
  have hOL (l : Fin r) : (G.dist o (L l) : ℤ) = 1 := by
    exact_mod_cast (dist_eq_one_iff_adj.mpr (after_hub_adj_leaf (k := k) q hq removed l))
  have hOL' (l : Fin r) : (G.dist (L l) o : ℤ) = 1 := by
    rw [SimpleGraph.dist_comm,hOL]
  have hLL (l l' : Fin r) : (G.dist (L l) (L l') : ℤ) = if l = l' then 0 else 2 := by
    by_cases he : l = l'
    · simp [he]
    · have hne : L l ≠ L l' := by
        intro he'
        apply he
        have hh := congrArg Subtype.val he'
        change some (Sum.inr l) = some (Sum.inr l') at hh
        simpa using hh
      have hh := afterLeafDist q hq removed l (L l') hne conn
      have hh' : (G.dist (L l) (L l') : ℤ) = 1 + G.dist o (L l') := by exact_mod_cast hh
      rw [hh', hOL, ite_eq_right he]
      norm_num
  have hAA (j j' : Fin k) (x : P j) :
      (∑ y : P j', (G.dist (A j x) (A j' y) : ℤ)) =
        if j = j' then (∑ y : P j, ((C j).dist x.val y.val : ℤ))
        else M j' * d j x + s := by
    by_cases h : j = j'
    · subst j'
      rw [ite_eq_left rfl]
      apply Finset.sum_congr rfl
      intro y _
      exact_mod_cast sameBranchAfterDist (r := r) q hq removed j x.val y.val (hc j _ _)
    · rw [ite_eq_right h]
      have hpair (y : P j') : (G.dist (A j x) (A j' y) : ℤ) = d j x + d j' y := by
        have hh := differentBranchAfterDist (r := r) q hq removed j j' h x.val y.val x.property hc
        rw [SimpleGraph.dist_comm (u := x.val) (v := root j)] at hh
        have hhZ := congrArg (fun m : ℕ => (m : ℤ)) hh
        push_cast at hhZ
        exact hhZ
      simp_rw [hpair, Finset.sum_add_distrib, hD]
      simp [M]
  have summedAcross (j : Fin k) (x : P j) :
      (∑ l : Fin k, ∑ y : P l, (G.dist (A j x) (A l y) : ℤ)) =
        (∑ y : P j, ((C j).dist x.val y.val : ℤ)) +
          (V-M j)*d j x + ((k : ℤ)-1)*s := by
    simp_rw [hAA]
    rw [diagonalAdjustment]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ y : P j, ((C j).dist x.val y.val : ℤ)) +
      (V*d j x + k*s) - (M j*d j x+s) = _
    ring
  have rowHub : (∑ v, (G.dist o v : ℤ)) = k*s+r := by
    rw [afterSum q hq removed]
    change (G.dist o o : ℤ) + (∑ j, ∑ x : P j, (G.dist o (A j x) : ℤ)) +
      (∑ l, (G.dist o (L l) : ℤ)) = _
    simp [hA, hD, hOL]
  have rowBranch (j : Fin k) (x : P j) :
      (∑ v, (G.dist (A j x) v : ℤ)) =
      (∑ y, ((C j).dist x.val y : ℤ)) +
        (V-M j)*d j x + ((k : ℤ)-1)*s + r*(1+d j x) := by
    rw [afterSum q hq removed]
    change (G.dist (A j x) o : ℤ) +
      (∑ l, ∑ y : P l, (G.dist (A j x) (A l y) : ℤ)) +
      (∑ l, (G.dist (A j x) (L l) : ℤ)) = _
    rw [hA',summedAcross]
    rw [branchSum q hq removed j]
    have hdiag : ((C j).dist x.val (root j) : ℤ) = d j x := by
      rw [SimpleGraph.dist_comm]
    rw [hdiag]
    simp_rw [hAL']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have rowLeaf (l : Fin r) : (∑ v, (G.dist (L l) v : ℤ)) =
      1 + V + k*s + ((r : ℤ)-1)*2 := by
    rw [afterSum q hq removed]
    change (G.dist (L l) o : ℤ) +
      (∑ j, ∑ x : P j, (G.dist (L l) (A j x) : ℤ)) +
      (∑ l', (G.dist (L l) (L l') : ℤ)) = _
    simp_rw [hOL',hAL,hLL,Finset.sum_add_distrib,hD]
    rw [diagonalAdjustment]
    simp [M, V]
    ring
  have rowBranchSum (j : Fin k) :
      (∑ x : P j, ∑ v, (G.dist (A j x) v : ℤ)) =
      (doubledWiener (C j) : ℤ) - s +
        (V-M j)*s + M j*(((k : ℤ)-1)*s) + r*(M j+s) := by
    simp_rw [rowBranch]
    have hw : (doubledWiener (C j) : ℤ) =
        s + ∑ x : P j, ∑ v, ((C j).dist x.val v : ℤ) := by
      unfold doubledWiener
      push_cast
      rw [branchSum q hq removed j, hS]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_add_distrib, hD,M]
    rw [hw]
    ring
  let W := ∑ j, (doubledWiener (C j) : ℤ)
  change (doubledWiener G : ℤ) =
    W + 2*s*((k : ℤ)-1)*V + 2*r + 2*r*(k*s+V) + 2*r*((r : ℤ)-1)
  have hG : (doubledWiener G : ℤ) = ∑ v, ∑ w, (G.dist v w : ℤ) := by
    unfold doubledWiener
    push_cast
    rfl
  rw [hG, afterSum q hq removed]
  change (∑ w, (G.dist o w : ℤ)) +
    (∑ j, ∑ x : P j, ∑ w, (G.dist (A j x) w : ℤ)) +
    (∑ l, ∑ w, (G.dist (L l) w : ℤ)) = _
  simp_rw [rowHub,rowBranchSum,rowLeaf]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [W,V]
  ring

theorem branchNonrootCard {k n : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (hn : 2 ≤ n) :
    (Fintype.card (NonrootPoint q removed j) : ℤ) =
      (n : ℤ)-1 - if j ∈ removed then 1 else 0 := by
  classical
  let o := branchRoot q hq removed j
  let e : {v : SurvivingPoint q removed j // v ≠ o} ≃ NonrootPoint q removed j :=
    Equiv.subtypeEquivRight fun v => by
      constructor
      · intro h hz
        exact h (Subtype.ext (Fin.ext hz))
      · intro h he
        exact h (congrArg (fun x => x.val.val) he)
  have hA : Fintype.card (NonrootPoint q removed j) + 1 =
      Fintype.card (SurvivingPoint q removed j) := by
    rw [← Fintype.card_congr e]
    simpa [Nat.add_comm] using Fintype.card_congr (Equiv.optionSubtypeNe o)
  have hB : Fintype.card (SurvivingPoint q removed j) =
      if j ∈ removed then n-1 else n := by
    by_cases h : j ∈ removed
    · let e := (survivingCycleEquivCut q removed j h).toEquiv
      rw [ite_eq_left h, Fintype.card_congr e]
      have hC : Fintype.card {x : Fin n // x ≠ q} + 1 = n := by
        simpa [Nat.add_comm] using Fintype.card_congr (Equiv.optionSubtypeNe q)
      change Fintype.card {v : Fin n // v ≠ q} = n-1
      omega
    · rw [ite_eq_right h, Fintype.card_congr (survivingCycleEquivFull q removed j h).toEquiv,
        Fintype.card_fin]
  by_cases h : j ∈ removed
  · rw [ite_eq_left h] at hB ⊢
    omega
  · rw [ite_eq_right h] at hB ⊢
    omega

def noDeletionIso {k n r : ℕ} (q : Fin n) :
    bouquetAfter (r := r) q (∅ : Finset (Fin k)) ≃g bouquet (k := k) (n := n) (r := r) where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v,by simp [bouquetRemoved]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private theorem chooseThreeTimesSix (n : ℕ) :
    6 * n.choose 3 = n*(n-1)*(n-2) := by
  simpa [(show Nat.factorial 3 = 6 by decide), Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 3).symm

theorem parameterBalance (t : ℕ) (ht : 0 < t) :
    let n := soltesGeneratedN t
    let k := soltesGeneratedK t
    let r := soltesGeneratedR t
    let b := soltesGeneratedB t
    let s := (9*t^2)^2
    4 ≤ n ∧ 1 ≤ b ∧ 2*b < n ∧ 1 ≤ k ∧
      b*(b-1)+(n-b-1)*(n-b) = 2*s ∧
      ((n : ℤ) * s - 2*(n.choose 3 : ℤ)) + 2*((k-1 : ℕ) * s+r : ℕ) = 0 := by
  dsimp [soltesGeneratedN, soltesGeneratedK, soltesGeneratedR, soltesGeneratedB]
  have hq : t ≤ t^2 := by nlinarith
  have hp : 1 ≤ t^2 := Nat.one_le_pow 2 t ht
  have hb : 3*t < 9*t^2 := by omega
  have hk : 1 ≤ 3*t^2-1 := by omega
  have hn : 4 ≤ 18*t^2 := by omega
  refine ⟨hn, by omega, by omega, hk, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 3*t ≤ 9*t^2 by omega),
      Nat.cast_sub (show 1 ≤ 9*t^2-3*t by omega),
      Nat.cast_sub (show 9*t^2-3*t ≤ 18*t^2 by omega),
      Nat.cast_sub (show 1 ≤ 18*t^2-(9*t^2-3*t) by omega)]
    ring
  · have hc := congrArg (fun a : ℕ => (a : ℤ)) (chooseThreeTimesSix (18*t^2))
    push_cast [Nat.cast_sub (show 1 ≤ 18*t^2 by omega),
      Nat.cast_sub (show 2 ≤ 18*t^2 by omega)] at hc
    have hk2 : 1 ≤ 3*t^2 := by omega
    push_cast [Nat.cast_sub hk, Nat.cast_sub hk2]
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    rw [mul_zero]
    linear_combination -hc

open SimpleGraph

theorem deletion_preserves_wiener {k q₀ r : ℕ} (hn : 2 ≤ q₀) (b : Fin (2*q₀))
    (hb : b.val ≠ 0) (hsmall : 2*b.val ≤ 2*q₀)
    (hbcount : b.val*(b.val-1)+(2*q₀-b.val-1)*(2*q₀-b.val) = 2*q₀^2)
    (hk : 1 ≤ k)
    (hbal : ((2*q₀ : ℕ) : ℤ) * (q₀^2 : ℕ) - 2*((2*q₀ : ℕ).choose 3 : ℤ) +
      2*((k-1 : ℕ) * q₀^2 + r : ℕ) = 0)
    (removed : Finset (Fin k)) :
    doubledWiener (bouquetAfter (r := r) b removed) =
      doubledWiener (bouquet (k := k) (n := 2*q₀) (r := r)) := by
  have hn' : 4 ≤ 2*q₀ := by omega
  let s : ℤ := (q₀^2 : ℕ)
  let n : ℤ := (2*q₀ : ℕ)
  let W : ℤ := (2*q₀ : ℕ)*s
  let Wcut : ℤ := 2*((2*q₀ : ℕ).choose 3 : ℤ)
  let B (removed : Finset (Fin k)) : ℤ := ∑ j : Fin k, if j ∈ removed then 1 else 0
  have conn (R : Finset (Fin k)) (j : Fin k) := BranchMetrics.connected hn' b R j
  have hS (R : Finset (Fin k)) (j : Fin k) :=
    BranchMetrics.transmission hn b hb R j hsmall hbcount
  have count (R : Finset (Fin k)) :
      (∑ j : Fin k, (Fintype.card (NonrootPoint b R j) : ℤ)) = k*(n-1) - B R := by
    simp_rw [branchNonrootCard b hb R _ (by omega : 2 ≤ 2*q₀)]
    simp [Finset.sum_sub_distrib, B, n]
    ring
  have sums (R : Finset (Fin k)) :
      (∑ j : Fin k, (doubledWiener (survivingCycle b R j) : ℤ)) =
      k*W + (Wcut-W)*B R := by
    have localEq (j : Fin k) : (doubledWiener (survivingCycle b R j) : ℤ) =
        W + (Wcut-W) * (if j ∈ R then 1 else 0) := by
      rw [BranchMetrics.wiener hn]
      split <;> simp [W,Wcut,s] <;> ring
    simp_rw [localEq, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [B, W]
  have hf (R : Finset (Fin k)) :
      (doubledWiener (bouquetAfter (r := r) b R) : ℤ) =
        k*W + (Wcut-W)*B R + 2*s*((k : ℤ)-1)*(k*(n-1)-B R) +
          2*r+2*r*(k*s+(k*(n-1)-B R))+2*r*((r : ℤ)-1) := by
    have h := afterWienerFromBranches (r := r) b hb R (conn R) (hS R)
    dsimp only at h
    rw [count R, sums R] at h
    exact h
  have ha : W-Wcut+2*s*((k : ℤ)-1)+2*r = 0 := by
    push_cast [Nat.cast_sub hk] at hbal
    dsimp [W,Wcut,s] at ⊢
    push_cast
    linear_combination hbal
  have hi : (doubledWiener (bouquetAfter (r := r) b removed) : ℤ) =
      doubledWiener (bouquetAfter (r := r) b (∅ : Finset (Fin k))) := by
    rw [hf removed, hf ∅]
    have hdiff : Wcut-W - 2*s*((k : ℤ)-1) - 2*r = 0 := by linear_combination -ha
    linear_combination (B removed - B ∅) * hdiff
  exact (Int.ofNat_inj.mp hi).trans
    (BranchMetrics.wienerIso (noDeletionIso b) (afterConnected b hb ∅ (conn ∅)))

open SimpleGraph
open scoped Sym2

private theorem afterEdge_cases {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k))
    {a b : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (h : (bouquetAfter q removed).Adj a b) :
    (∃ (j : Fin k) (x y : SurvivingPoint q removed j),
      (survivingCycle q removed j).Adj x y ∧ a = afterPoint hq x ∧ b = afterPoint hq y) ∨
    (∃ l : Fin r, (a = afterHub q hq removed ∧ b = afterLeaf q hq removed l) ∨
      (a = afterLeaf q hq removed l ∧ b = afterHub q hq removed)) := by
  have he : bouquet.Adj a.val b.val := h
  rcases (bouquetEdge _ _).mp he with ⟨_, ⟨j,x,y,hxy,ha,hb⟩ | ⟨l,h|h⟩⟩
  · have hax := (point_survives q hq removed j x).mp (ha ▸ a.property)
    have hby := (point_survives q hq removed j y).mp (hb ▸ b.property)
    exact Or.inl ⟨j,⟨x,hax⟩,⟨y,hby⟩,hxy,Subtype.ext ha,Subtype.ext hb⟩
  · exact Or.inr ⟨l,Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩
  · exact Or.inr ⟨l,Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩

private theorem afterProjection_other {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j j' : Fin k) (h : j' ≠ j) (x : SurvivingPoint q removed j') :
    afterProject q hq removed j (afterPoint (r := r) hq x) = branchRoot q hq removed j := by
  apply Subtype.ext
  change projectBranch _ j (bouquetAt j' x.val) = _
  simp [projectBranch_at, h, branchRoot]

private theorem afterProjection_hub {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) :
    afterProject q hq removed j (afterHub (r := r) q hq removed) =
      branchRoot q hq removed j := rfl

private theorem afterProjection_leaf {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (l : Fin r) :
    afterProject q hq removed j (afterLeaf q hq removed l) =
      branchRoot q hq removed j := rfl

private theorem projectDeleteWalk {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (j : Fin k) (x y : SurvivingPoint q removed j)
    {a b : {v : BouquetVertex k n r // v ∉ bouquetRemoved q removed}}
    (p : ((bouquetAfter q removed).deleteEdges {s(afterPoint hq x, afterPoint hq y)}).Walk a b) :
    ((survivingCycle q removed j).deleteEdges {s(x,y)}).Reachable
      (afterProject q hq removed j a) (afterProject q hq removed j b) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons a c b edge p ih =>
    have ⟨he, hnot⟩ := deleteEdges_adj.mp edge
    rcases afterEdge_cases q hq removed he with ⟨j',u,v,hu,rfl,rfl⟩ | ⟨l,h|h⟩
    · by_cases hj : j' = j
      · subst j'
        have hne : s(u,v) ∉ ({s(x,y)} : Set (Sym2 (SurvivingPoint q removed j))) := by
          intro hm
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
          apply hnot
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inl ⟨rfl,rfl⟩
          · exact Or.inr ⟨rfl,rfl⟩
        simp only [afterProject_point] at ih ⊢
        exact (deleteEdges_adj.mpr ⟨hu,hne⟩).reachable.trans ih
      · simpa only [afterProjection_other q hq removed j j' hj] using ih
    · obtain ⟨rfl,rfl⟩ := h
      simpa only [afterProjection_hub,afterProjection_leaf] using ih
    · obtain ⟨rfl,rfl⟩ := h
      simpa only [afterProjection_hub,afterProjection_leaf] using ih

theorem bouquetAfter_isTree_of_branches {k n r : ℕ} (q : Fin n) (hq : q.val ≠ 0)
    (removed : Finset (Fin k)) (hc : ∀ j, (survivingCycle q removed j).IsTree) :
    (bouquetAfter (r := r) q removed).IsTree := by
  refine ⟨afterConnected q hq removed (fun j => (hc j).connected), ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b h
  rcases afterEdge_cases q hq removed h with ⟨j,x,y,he,rfl,rfl⟩ | ⟨l,hh⟩
  · apply isBridge_iff.mpr
    intro ⟨p⟩
    have hb := (isAcyclic_iff_forall_adj_isBridge.mp (hc j).isAcyclic) he
    apply isBridge_iff.mp hb
    simpa only [afterProject_point] using (projectDeleteWalk q hq removed j x y p)
  · rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply isBridge_iff.mpr
      intro hr
      obtain ⟨p⟩ := hr.symm
      cases p with
      | cons h _ =>
        have ⟨he, hno⟩ := deleteEdges_adj.mp h
        have eq := after_leaf_neighbor q hq removed l he
        apply hno
        rw [eq, Set.mem_singleton_iff, Sym2.eq_iff]
        exact Or.inr ⟨rfl,rfl⟩
    · apply isBridge_iff.mpr
      intro ⟨p⟩
      cases p with
      | cons h _ =>
        have ⟨he, hno⟩ := deleteEdges_adj.mp h
        have eq := after_leaf_neighbor q hq removed l he
        apply hno
        rw [eq, Set.mem_singleton_iff]

theorem allAfterTree {k n r : ℕ} (hn : 4 ≤ n) (q : Fin n) (hq : q.val ≠ 0) :
    (bouquetAfter (r := r) q (Finset.univ : Finset (Fin k))).IsTree := by
  apply bouquetAfter_isTree_of_branches q hq
  intro j
  let e : survivingCycle q Finset.univ j ≃g deleteVertices (cycleGraph n) {q} :=
    (survivingCycleEquivCut q Finset.univ j (Finset.mem_univ j)).trans (BranchMetrics.singletonCutIso q)
  exact e.isTree_iff.mpr ((pathDeletionIso hn q).isTree_iff.mp (isTree_pathGraph.mpr (by omega)))

open SimpleGraph

private theorem transportWiener {n m k r : ℕ} (h : n = m) (b : Fin n)
    (R : Finset (Fin k))
    (he : doubledWiener (bouquetAfter (r := r) (Fin.cast h b) R) =
      doubledWiener (bouquet (k := k) (n := m) (r := r))) :
    doubledWiener (bouquetAfter (r := r) b R) =
      doubledWiener (bouquet (k := k) (n := n) (r := r)) := by
  subst m
  exact he

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  let n := soltesGeneratedN t
  let k := soltesGeneratedK t
  let r := soltesGeneratedR t
  let q := 9*t^2
  have hn : n = 2*q := by dsimp [n, q, soltesGeneratedN]; ring
  obtain ⟨h4,hb,hsmall,hk,hbcount,hbal⟩ := parameterBalance t ht
  change 4 ≤ n at h4
  change 1 ≤ soltesGeneratedB t at hb
  change 2*soltesGeneratedB t < n at hsmall
  change 1 ≤ k at hk
  let b : Fin n := ⟨soltesGeneratedB t,by omega⟩
  have bne : b.val ≠ 0 := by change soltesGeneratedB t ≠ 0; omega
  have conn (R : Finset (Fin k)) (j : Fin k) := BranchMetrics.connected h4 b R j
  refine ⟨b, rfl, ?_, ?_, allAfterTree h4 b bne⟩
  · exact (noDeletionIso b).connected_iff.mp (afterConnected b bne ∅ (conn ∅))
  · intro R
    refine ⟨afterConnected b bne R (conn R), ?_⟩
    have hq : 2 ≤ q := by omega
    have hb' : (Fin.cast hn b).val ≠ 0 := bne
    have hs' : 2*(Fin.cast hn b).val ≤ 2*q := by
      change 2*soltesGeneratedB t ≤ 2*q
      omega
    have hB' : (Fin.cast hn b).val*((Fin.cast hn b).val-1) +
        (2*q-(Fin.cast hn b).val-1)*(2*q-(Fin.cast hn b).val) = 2*q^2 := by
      change soltesGeneratedB t * (soltesGeneratedB t - 1) +
        (2*q-soltesGeneratedB t-1)*(2*q-soltesGeneratedB t) = 2*q^2
      rw [← hn]
      exact hbcount
    have hbal' : ((2*q : ℕ) : ℤ) * (q^2 : ℕ) - 2*((2*q : ℕ).choose 3 : ℤ) +
        2*((k-1 : ℕ) * q^2+r : ℕ) = 0 := by
      rw [← hn]
      exact hbal
    exact transportWiener hn b R (deletion_preserves_wiener hq (Fin.cast hn b) hb' hs' hB' hk hbal' R)
