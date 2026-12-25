import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! ## CoreLC -/
/-! Simple graphs, local complementation and hidden-centre decks. -/
namespace LC
variable {V : Type} [DecidableEq V]
abbrev Graph (V : Type) := V → V → Bool

structure Simple (G : Graph V) : Prop where
  diag : ∀ x, G x x = false
  symm : ∀ x y, G x y = G y x

def lc (G : Graph V) (v : V) : Graph V := fun x y =>
  G x y ^^ (decide (x ≠ y) && G v x && G v y)

def Maps (R : V → Bool) (G H : Graph V) (p : Equiv.Perm V) : Prop :=
  (∀ i, R i = true → p i = i) ∧ ∀ x y, G x y = H (p x) (p y)

def Iso (R : V → Bool) (G H : Graph V) : Prop := ∃ p, Maps R G H p

/-- The outer permutation is a perfect matching of the *occurrences* of cards.
The inner permutation is chosen independently on each matched pair. -/
def Deck (R : V → Bool) (G H : Graph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ v, Iso R (lc G v) (lc H (σ v))

variable {G H : Graph V} {R : V → Bool}

theorem Simple.lc_simple (g : Simple G) (v : V) : Simple (lc G v) := by
  constructor
  · intro x; simp [lc, g.diag]
  · intro x y
    unfold lc
    by_cases e : x = y
    · subst y; rfl
    simp [e, Ne.symm e, g.symm x y, Bool.and_comm]

@[simp] theorem keep (g : Simple G) (v x : V) : lc G v v x = G v x := by
  simp [lc, g.diag]

theorem twice (g : Simple G) (v : V) : lc (lc G v) v = G := by
  funext x y
  simp only [lc, g.diag, Bool.and_false, Bool.false_and, Bool.xor_false]
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

omit [DecidableEq V] in
theorem Iso.symm (h : Iso R G H) : Iso R H G := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨p.symm, fun i hi => p.symm_apply_eq.mpr (hp i hi).symm, ?_⟩
  intro x y
  simpa using (e (p.symm x) (p.symm y)).symm

theorem Deck.symm (h : Deck R G H) : Deck R H G := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.symm, fun x => ?_⟩
  simpa using (hp (p.symm x)).symm

theorem Maps.complement {p : Equiv.Perm V} (m : Maps R G H p) (v : V) :
    Maps R (lc G v) (lc H (p v)) p := by
  refine ⟨m.1, fun x y => ?_⟩
  simp [lc, m.2, p.injective.eq_iff]

theorem same_centre {v w : V} {p : Equiv.Perm V} (g : Simple G) (h : Simple H)
    (e : Maps R (lc G v) (lc H w) p) (he : p v = w) : Iso R G H := by
  refine ⟨p, ?_⟩
  simpa only [he, twice g, twice h] using e.complement v

variable [Fintype V]
def wt (f : V → Bool) : ℕ := ∑ x, (f x).toNat
def deg (G : Graph V) (x : V) := wt (G x)

omit [DecidableEq V] in
theorem wt_eq {f g : V → Bool} (p : Equiv.Perm V) (he : ∀ x, f x = g (p x)) :
    wt f = wt g := by
  unfold wt
  simp only [he]
  exact Equiv.sum_comp p (fun i => (g i).toNat)

omit [DecidableEq V] in
theorem Maps.degree {p : Equiv.Perm V} (m : Maps R G H p) (v : V) :
    deg G v = deg H (p v) := wt_eq p (m.2 v)

def Bound (K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (R : V → Bool) (G H : Graph V),
   2 ≤ wt R → wt (fun x => !(R x)) ≤ K → Simple G → Simple H → Deck R G H → Iso R G H

end LC

/-! ## PMWheel -/
namespace LC.Exhibit

abbrev I := Fin 5
abbrev C := Option I
def rim (x y : I) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ x.val + 4 = y.val ∨ y.val + 4 = x.val
instance (x y : I) : Decidable (rim x y) := by unfold rim; infer_instance
def wheel : Graph C
  | none, none => false
  | some x, some y => decide (rim x y)
  | _, _ => true
def prism := lc wheel (some 0)

theorem sw : Simple wheel := by
  constructor
  · rintro (_|x)
    · rfl
    simp [wheel,rim]
  rintro (_|x) (_|y) <;> try rfl
  simp [wheel,rim,or_comm,or_left_comm]

def pos : C → Fin 3
  | none => 0
  | some x => ⟨(x.val+1)/2,by omega⟩
def side : C → Bool
  | none => false
  | some x => decide (x.val ≤ 1 ∨ x.val = 4)

def place (a : Bool × Fin 3) : C :=
  if a.2.val = 0 then (if a.1 then some 0 else none) else
    some ⟨if a.1 then 3*a.2.val-2 else a.2.val+1, by split <;> omega⟩

def chart : C ≃ Bool × Fin 3 where
  toFun x := (side x,pos x)
  invFun := place
  left_inv := by
    rintro (_|x)
    · rfl
    simp [place,side,pos]
    split_ifs <;> first | omega | (apply congrArg some; apply Fin.ext; simp; omega)
  right_inv := by
    rintro ⟨b,j⟩
    by_cases e : j.val = 0
    · have a : j = 0 := Fin.ext e
      subst j
      cases b <;> rfl
    cases b <;> simp [place,e,side,pos,Fin.ext_iff] <;> omega

theorem dec_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    decide P = decide Q ↔ (P ↔ Q) := by rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]

theorem xor_true_iff (b c : Bool) : (b ^^ c) = true ↔ ¬(b = true ↔ c = true) := by
  cases b <;> cases c <;> simp

set_option maxHeartbeats 3000000 in
theorem prism_shape (x y : C) :
    prism x y = true ↔ x ≠ y ∧ (side x = side y ∨ pos x = pos y) := by
  cases x <;> cases y <;>
    simp only [prism,lc,wheel,side,pos,xor_true_iff,Bool.and_eq_true,decide_eq_true_eq,dec_eq] <;>
    simp [rim] <;> try omega
  rename_i x y
  by_cases h : x = y
  · subst y; simp
  simp only [h,not_false_eq_true, true_and]
  have q : x.val ≠ y.val := fun e => h (Fin.ext e)
  omega

def move (v : C) : Equiv.Perm C :=
  chart.trans ((Equiv.prodCongr (Equiv.swap (side v) (side (some 0)))
    (Equiv.swap (pos v) (pos (some 0)))).trans chart.symm)

theorem move_base (v : C) : move v v = some 0 := by
  apply chart.injective
  simp only [move,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (Equiv.swap _ _ (side v),Equiv.swap _ _ (pos v)) = _
  simp [chart]

theorem move_preserves (v x y : C) : prism x y = prism (move v x) (move v y) := by
  have shape (z w : C) : prism z w = true ↔
      z ≠ w ∧ ((chart z).1 = (chart w).1 ∨ (chart z).2 = (chart w).2) :=
    prism_shape _ _
  apply Bool.eq_iff_iff.mpr
  rw [shape,shape,(move v).injective.ne_iff]
  simp [move]

def rot (v : I) : Equiv.Perm I where
  toFun x := ⟨(x.val + 5 - v.val) % 5, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + v.val) % 5,Nat.mod_lt _ (by omega)⟩
  left_inv x := by apply Fin.ext; simp only; omega
  right_inv x := by apply Fin.ext; simp only; omega

theorem rot_base (v : I) : rot v v = 0 := by
  apply Fin.ext; simp [rot]

theorem rot_preserves (v : I) (x y : C) :
    wheel x y = wheel (Equiv.optionCongr (rot v) x) (Equiv.optionCongr (rot v) y) := by
  apply Bool.eq_iff_iff.mpr
  cases x <;> cases y <;> simp [wheel,rot,rim]
  omega

def twiceRim : Equiv.Perm I where
  toFun x := ⟨(2*x.val)%5,Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(3*x.val)%5,Nat.mod_lt _ (by omega)⟩
  left_inv x := by apply Fin.ext; simp only; omega
  right_inv x := by apply Fin.ext; simp only; omega

theorem hub (x y : C) :
    lc wheel none x y = wheel (Equiv.optionCongr twiceRim x) (Equiv.optionCongr twiceRim y) := by
  apply Bool.eq_iff_iff.mpr
  cases x <;> cases y <;> simp only [lc,xor_true_iff,Bool.and_eq_true,decide_eq_true_eq] <;> simp [wheel,twiceRim,rim]
  rename_i x y
  by_cases h : x = y
  · subst y; simp
  simp only [h,not_false_eq_true,iff_true]
  have q : x.val ≠ y.val := fun e => h (Fin.ext e)
  have mod5 (v : I) : (2 * v.val) % 5 = if 2 * v.val < 5 then 2*v.val else 2*v.val - 5 := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega : 5 ≤ 2*v.val),Nat.mod_eq_of_lt (by omega)]
  rw [mod5,mod5]
  split_ifs <;> omega

end LC.Exhibit

/-! ## PMPrism -/
namespace LC.Exhibit

abbrev X := C ⊕ I
def fix : X → Bool := Sum.elim (fun _ => false) (fun _ => true)
def pad (T : Graph C) : Graph X
  | .inl x,.inl y => T x y
  | _,_ => false

theorem pad_simple {T : Graph C} (g : Simple T) : Simple (pad T) := by
  constructor
  · rintro (x|i)
    · exact g.diag x
    rfl
  rintro (x|i) (y|j) <;> try rfl
  exact g.symm x y

theorem core (T : Graph C) (v : C) : lc (pad T) (.inl v) = pad (lc T v) := by
  funext x y
  cases x <;> cases y <;> simp [lc,pad]

theorem isolated (T : Graph C) (v : I) : lc (pad T) (.inr v) = pad T := by
  funext x y
  simp [lc,pad]

theorem lift {S T : Graph C} (p : Equiv.Perm C) (e : ∀ x y, S x y = T (p x) (p y)) :
    Iso fix (pad S) (pad T) := by
  refine ⟨Equiv.sumCongr p (Equiv.refl _),?_,?_⟩
  · rintro (x|i) <;> simp [fix]
  rintro (x|i) (y|j) <;> simp [pad,e]

theorem lc_ren {S : Graph C} (p : Equiv.Perm C)
    (e : ∀ x y, S x y = S (p x) (p y)) (v : C) :
    Iso fix (pad (lc S v)) (pad (lc S (p v))) := by
  apply lift p
  intro x y
  simp only [lc,e x y,e v x,e v y,p.injective.ne_iff]

theorem at_prism (v : C) : Iso fix (pad (lc prism v)) (pad wheel) := by
  have t := lc_ren (move v) (move_preserves v) v
  rw [move_base] at t
  simpa only [prism,twice sw] using t

theorem at_rim (v : I) : Iso fix (pad (lc wheel (some v))) (pad prism) := by
  have t := lc_ren _ (rot_preserves v) (some v)
  change Iso _ _ (pad (lc wheel (some (rot v v)))) at t
  rw [rot_base] at t
  exact t

def matchCenter : X → X
  | .inl none => .inl none
  | .inl (some i) => .inr i
  | .inr i => .inl (some i)
theorem match_back : Function.Involutive matchCenter := by
  rintro ((_ | _) | _) <;> rfl

theorem same_deck : Deck fix (pad prism) (pad wheel) := by
  refine ⟨⟨matchCenter,matchCenter,match_back,match_back⟩,?_⟩
  intro x
  change Iso _ _ (lc _ (matchCenter x))
  rcases x with (_|i)|i
  · rw [matchCenter,core,core]
    obtain ⟨p,e⟩ := at_prism none
    obtain ⟨q,h⟩ := (lift _ hub).symm
    exact ⟨p.trans q, fun i t => (congrArg q (e.1 i t)).trans (h.1 i t),
      fun i j => (e.2 i j).trans (h.2 _ _)⟩
  · rw [matchCenter,core,isolated]
    exact at_prism _
  rw [matchCenter,isolated,core]
  exact (at_rim i).symm

theorem no_isolates (x : C) : ∃ y, prism x y = true := by
  let v := (move x).symm none
  refine ⟨v,?_⟩
  rw [move_preserves x x v,move_base,show move x v = none from (move x).apply_symm_apply _]
  exact keep sw (some 0) none

theorem noniso (R : X → Bool) : ¬ Iso R (pad prism) (pad wheel) := by
  rintro ⟨p,_,e⟩
  obtain ⟨w,hw⟩ := p.surjective (.inl none)
  rcases w with x|i
  · let v := (move x).symm (some 2)
    have ve : move x v = some 2 := (move x).apply_symm_apply _
    have u : v ≠ x := by
      intro eq; rw [eq,move_base] at ve
      have q := congrArg Fin.val (Option.some.inj ve)
      omega
    obtain ⟨z,hz⟩ := no_isolates v
    have m := e (.inl v) (.inl z)
    have n := e (.inl x) (.inl v)
    rw [hw] at n
    change prism v z = _ at m
    change prism x v = _ at n
    rw [move_preserves x x v,move_base,ve,prism,keep sw] at n
    cases t : p (.inl v) with
    | inl a =>
      cases a with
      | none => exact u (Sum.inl.inj (p.injective (t.trans hw.symm)))
      | some a =>
        rw [t] at n
        simp [pad,wheel,rim] at n
    | inr a => rw [t,hz] at m; contradiction
  obtain ⟨z,ez⟩ := p.surjective (.inl (some 0))
  have t := e (.inr i) z
  rw [hw,ez] at t
  contradiction

theorem numbers : wt fix = 5 ∧ wt (fun i => !(fix i)) = 6 := by
  simp [wt,Fintype.sum_sum_type,fix,X,C,I]

theorem sharp (K : ℕ) (h : Bound K) : K ≤ 5 := by
  by_contra bad
  obtain ⟨r,k⟩ := numbers
  exact noniso fix (h X fix _ _ (by omega) (by omega)
    (pad_simple (sw.lc_simple _)) (pad_simple sw) same_deck)
theorem eleven : Fintype.card X = 11 ∧ wt fix = 5 ∧ wt (fun x => !fix x) = 6 ∧
    Simple (pad prism) ∧ Simple (pad wheel) ∧ Deck fix (pad prism) (pad wheel) ∧
    ∀ R, ¬Iso R (pad prism) (pad wheel) :=
  ⟨by simp [X,C,I],numbers.1,numbers.2,pad_simple (sw.lc_simple _),
    pad_simple sw,same_deck,noniso⟩

end LC.Exhibit

/-! ## Labels -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → Bool} {G H : Graph V} {i j v : V}

omit [DecidableEq V] in
theorem wt_le {f g : V → Bool} (h : ∀ x, f x = true → g x = true) :
    wt f ≤ wt g := by
  unfold wt
  have eq : (∑ x, (f x).toNat) + (∑ x, ((g x).toNat - (f x).toNat)) =
      ∑ x, (g x).toNat := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    specialize h x
    cases ef : f x <;> cases eg : g x <;> simp_all
  omega

theorem wt_strict {f g : V → Bool} (h : ∀ x, f x = true → g x = true)
    (i : V) (hf : f i = false) (hg : g i = true) :
    wt f < wt g := by
  have hle : wt (fun x => f x || decide (x = i)) ≤ wt g := by
    apply wt_le
    intro x hx
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hx
    rcases hx with hh|rfl
    · exact h _ hh
    · exact hg
  have eq : wt (fun x => f x || decide (x = i)) = wt f + 1 := by
    have hh (x : V) : (f x || decide (x = i)).toNat =
        (f x).toNat + if x = i then 1 else 0 := by
      by_cases e : x = i
      · subst x; simp [hf]
      simp [e]
    simp [wt, hh, Finset.sum_add_distrib]
  omega

def cm (G : Graph V) (i j : V) := fun t => G t i && G t j
def dif (G : Graph V) (i j : V) := fun t => decide (t ≠ i) && decide (t ≠ j) && (G t i ^^ G t j)
omit [Fintype V] in
theorem lc_entry (e : i ≠ j) (G : Graph V) (v : V) :
    lc G v i j = (G i j ^^ cm G i j v) := by simp [lc, cm, e]

omit [Fintype V] in
theorem common_dif (e : cm G i j v = true) :
    dif (lc G v) i j = dif G i j := by
  simp only [cm, Bool.and_eq_true] at e
  funext x
  unfold dif lc
  rw [e.1,e.2]
  by_cases a : x = i
  · subst x; simp
  by_cases b : x = j
  · subst x; simp
  simp only [a,b,ne_eq,not_false_eq_true,decide_true,Bool.true_and,Bool.and_true]
  rw [Bool.xor_comm (G x j) (G v x), Bool.xor_assoc (G x i) (G v x), ← Bool.xor_assoc (G v x), Bool.xor_self, Bool.false_xor]

theorem Iso.difEq (d : Iso R G H) (ri : R i = true) (rj : R j = true) :
    wt (dif G i j) = wt (dif H i j) := by
  obtain ⟨p,hp,he⟩ := d
  apply wt_eq p
  intro x
  unfold dif
  have t : (p x ≠ i) ↔ x ≠ i := by
    have q : (p x ≠ p i) ↔ x ≠ i := p.injective.ne_iff
    rwa [hp i ri] at q
  have u : (p x ≠ j) ↔ x ≠ j := by
    have q : (p x ≠ p j) ↔ x ≠ j := p.injective.ne_iff
    rwa [hp j rj] at q
  simp only [he,hp _ ri,hp _ rj,t,u]

omit [DecidableEq V] [Fintype V] in
theorem Iso.edge (d : Iso R G H) (ri : R i = true) (rj : R j = true) :
    G i j = H i j := by
  obtain ⟨p,hp,he⟩ := d
  simpa only [hp _ ri,hp _ rj] using he i j

theorem edge_impossible (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (rj : R j = true) (a : G i j = false) (b : H i j = true) :
    False := by
  have ij : i ≠ j := by rintro rfl; simp [h.diag] at b
  obtain ⟨p, m⟩ := d
  have co (x : V) : (!cm G i j x) = cm H i j (p x) := by
    have he := (m x).edge ri rj
    rw [lc_entry ij, lc_entry ij, a, b] at he
    cases hg : cm G i j x <;> cases hh : cm H i j (p x) <;> simp_all
  have eq := wt_eq (f := fun x => !cm G i j x) (g := cm H i j) p co
  have up : wt (dif G i j) < wt (cm H i j) := by
    rw [←eq]
    apply wt_strict _ i
    · simp [dif]
    · simp [cm,g.diag]
    · intro x hx
      simp only [dif,Bool.and_eq_true] at hx
      unfold cm
      have he := hx.2
      cases e : G x i <;> cases f : G x j <;> simp_all
  have low : wt (cm H i j) ≤ wt (dif (lc H i) i j) := by
    apply wt_le
    · intro x hx
      simp only [cm, Bool.and_eq_true] at hx
      have xi : x ≠ i := by rintro rfl; simpa [h.diag] using hx.1
      have xj : x ≠ j := by rintro rfl; simpa [h.diag] using hx.2
      simp [dif,lc,h.diag,hx.1,hx.2,h.symm i x,b,xi,xj]
  have tv : cm G i j (p.symm i) = true := by
    have k := co (p.symm i)
    simpa [cm,h.diag] using k
  have same := (m (p.symm i)).difEq ri rj
  rw [common_dif tv,p.apply_symm_apply] at same
  omega

theorem fixed_graph (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (rj : R j = true) : G i j = H i j := by
  cases a : G i j <;> cases b : H i j
  · rfl
  · exact (edge_impossible g h d ri rj a b).elim
  · exact (edge_impossible h g d.symm ri rj b a).elim
  · rfl

theorem fully_named (g : Simple G) (h : Simple H) (d : Deck (fun _ => true) G H) :
    G = H := by
  funext i j
  exact fixed_graph g h d (i:=i) (j:=j) rfl rfl
end LC

/-! ## Degrees -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {i j v : V}
variable {R : V → Bool} {G H : Graph V}

omit [DecidableEq V] in
theorem Iso.degree (iso : Iso R G H) (ri : R i = true) :
    deg G i = deg H i := by
  obtain ⟨p,h⟩ := iso
  simpa only [h.1 i ri] using h.degree i

omit [Fintype V] in
theorem not_adj (a : G v i = false) : lc G v i = G i := by
  funext x
  simp [lc,a]

theorem deg_fixed (a : G v i = false) : deg (lc G v) i = deg G i := by
  simp only [deg,not_adj a]

theorem refocus (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (rj : R j = true) (ij : i ≠ j)
    (ne : deg G i ≠ deg H i) :
    deg (lc G i) j = deg H j := by
  obtain ⟨p,m⟩ := d
  have e := fixed_graph g h (show Deck R G H from ⟨p,m⟩) ri rj
  have z := (m i).edge ri rj
  have x := (m i).degree ri
  rw [deg_fixed (g.diag i)] at x
  have a : H (p i) i = true := by
    cases b : H (p i) i
    · rw [deg_fixed b] at x
      exact (ne x).elim
    · rfl
  have b : H (p i) j = false := by
    rw [keep g, e, lc_entry ij] at z
    simp only [cm, a,Bool.true_and] at z
    cases c : H (p i) j <;> cases t : H i j <;> simp [c,t] at z ⊢
  exact ((m i).degree rj).trans (deg_fixed b)

theorem common_count (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (rj : R j = true) (ij : i ≠ j) :
    wt (cm G i j) = wt (cm H i j) ∧
    ((∃ t, cm G i j t = true) → wt (dif G i j) = wt (dif H i j)) := by
  have eq := fixed_graph g h d ri rj
  obtain ⟨p,m⟩ := d
  have e (t : V) : cm G i j t = cm H i j (p t) := by
    have s := (m t).edge ri rj
    rw [lc_entry ij, lc_entry ij, eq] at s
    cases q : H i j <;> simp_all
  refine ⟨wt_eq p e, ?_⟩
  rintro ⟨t,ht⟩
  have a := (m t).difEq ri rj
  rwa [common_dif ht, common_dif ((e t).symm.trans ht)] at a

theorem deg_sum (g : Simple G) (ij : i ≠ j) :
    deg G i + deg G j = wt (dif G i j) + (wt (cm G i j) + wt (cm G i j)) +
    ((G i j).toNat + (G i j).toNat) := by
  have add (k : V) : (G i j).toNat =
      ∑ x : V, if x = k then (G i j).toNat else 0 := by simp
  conv_rhs => rhs; lhs; rw [add i]
  conv_rhs => rhs; rhs; rw [add j]
  simp only [deg,wt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold dif cm
  by_cases a : x = i
  · subst x; simp [g.diag,ij,g.symm j i]
  by_cases b : x = j
  · subst x; simp [g.diag,Ne.symm ij]
  simp only [g.symm i x, g.symm j x]
  simp [a,b]
  cases G x i <;> cases G x j <;> rfl

theorem shifted (g : Simple G) (ij : i ≠ j) (a : G i j = true) :
    deg (lc G i) j = wt (dif G i j) + 1 := by
  have one : 1 = ∑ x : V, if x = i then (1 : ℕ) else 0 := by simp
  rw [one]
  simp only [deg,wt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold dif lc
  by_cases b : x = i
  · subst x; simp [g.diag,g.symm j i,a]
  by_cases c : x = j
  · subst x; simp [g.diag,Ne.symm ij]
  simp [b,c,Ne.symm c,a,g.symm j x,g.symm i x,Bool.xor_comm]

theorem isolated (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (rj : R j = true) (ij : i ≠ j)
    (ne : deg G i ≠ deg H i) :
    G i j = false ∧ (∀ x, cm G i j x = false) := by
  have gg := deg_sum g ij
  have hh := deg_sum h ij
  have eq := fixed_graph g h d ri rj
  have s := refocus g h d ri rj ij ne
  have t := refocus h g d.symm ri rj ij ne.symm
  have ⟨cc,df⟩ := common_count g h d ri rj ij
  rw [←eq] at hh
  have nc : ∀ x, cm G i j x = false := by
    intro x
    cases hx : cm G i j x with
    | false => rfl
    | true =>
      have ed := df ⟨x,hx⟩
      cases a : G i j with
      | false =>
        rw [deg_fixed a] at s
        omega
      | true =>
        rw [shifted g ij a] at s
        rw [shifted h ij (eq.symm.trans a)] at t
        omega
  have c0 : wt (cm G i j) = 0 := by simp [wt,nc]
  refine ⟨?_,nc⟩
  cases a : G i j with
  | false => rfl
  | true =>
    rw [shifted g ij a] at s
    rw [shifted h ij (eq.symm.trans a)] at t
    simp only [a,Bool.toNat_true] at gg hh
    have gi : 1 ≤ deg G i := by
      have l := wt_strict (f:=fun _ => false) (g:=G i) (by simp) j rfl a
      simpa [wt,deg] using l
    have hi : 1 ≤ deg H i := by
      have l := wt_strict (f:=fun _ => false) (g:=H i) (by simp) j rfl (eq.symm.trans a)
      simpa [wt,deg] using l
    omega

end LC

/-! ## Counts -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → Bool} {i j a b c d : V} {G H : Graph V}

omit [DecidableEq V] in
theorem compl_wt (f : V → Bool) : wt f + wt (fun x => !f x) = Fintype.card V := by
  have k (x : V) : (f x).toNat + (!f x).toNat = 1 := by cases f x <;> rfl
  simp only [wt, ← Finset.sum_add_distrib, k]
  simp

theorem same_wt {f g : V → Bool} (le : ∀ x, f x = true → g x = true)
    (eq : wt f = wt g) : f = g := by
  funext x
  cases a : f x <;> cases b : g x
  · rfl
  · exact (ne_of_lt (wt_strict le x a b) eq).elim
  · exact ((le x a).symm.trans b)
  · rfl

theorem add_one (s : V → Bool) (a : V) (h : s a = false) :
    wt (fun x => s x || decide (x = a)) = wt s + 1 := by
  have hh (x : V) : (s x || decide (x = a)).toNat =
      (s x).toNat + if x = a then 1 else 0 := by
    by_cases e : x = a
    · subst x; simp [h]
    simp [e]
  simp [wt, hh, Finset.sum_add_distrib]

theorem other (r : 2 ≤ wt R) (i : V) : ∃ j, R j = true ∧ i ≠ j := by
  by_contra bad
  have h : wt R ≤ wt (fun x => decide (x = i)) := by
    apply wt_le
    intro x hx
    exact decide_eq_true (by by_contra e; exact bad ⟨x,hx,Ne.symm e⟩)
  have t := add_one (fun _ => false) i rfl
  simp [wt] at h t r
  omega

theorem restrict_row (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (neq : deg G i ≠ deg H i) :
    ∀ x, G i x = true → (!R x) = true := by
  intro x hx
  cases eq : R x
  · rfl
  have ne : i ≠ x := by rintro rfl; simp [g.diag] at hx
  exact ((isolated g h d ri eq ne neq).1.symm.trans hx)

theorem needs (g : Simple G) (h : Simple H) (ri : R i = true)
    (p : Equiv.Perm V) (m : ∀ t, Iso R (lc G t) (lc H (p t)))
    (neq : deg G i ≠ deg H i) (t : V) :
    (!G i t) = true → H i (p t) = true := by
  intro ht
  have a : G t i = false := by simpa [g.symm t i] using ht
  have eq := (m t).degree ri
  cases b : H i (p t) with
  | true => rfl
  | false =>
    rw [deg_fixed a,deg_fixed ((h.symm _ _).trans b)] at eq
    exact (neq eq).elim

theorem parity_eq (g : Simple G) (ij : i ≠ j) (a : G i j = true) :
    deg G i + deg G j = deg (lc G i) j + 1 + 2 * wt (cm G i j) := by
  have b := deg_sum g ij
  have c := shifted g ij a
  simp only [a,Bool.toNat_true] at b
  omega

theorem nonsaturated (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (gt : deg H i < deg G i) : deg G i = wt (fun x => !R x) := by
  have ne := Ne.symm (ne_of_lt gt)
  have le : deg G i ≤ wt (fun x => !R x) := wt_le (restrict_row g h d ri ne)
  by_contra bad
  obtain ⟨p,m⟩ := d
  have nd := needs g h ri p m ne
  have l := wt_le (f:=fun x => !G i x) (g:=fun x => H i (p x)) nd
  have q : wt (fun x => H i (p x)) = deg H i := wt_eq p (fun _ => rfl)
  have card := compl_wt R
  have pg : deg G i + wt (fun x => !G i x) = Fintype.card V := compl_wt _
  have x0 : deg G i = 4 := by omega
  have y0 : deg H i = 3 := by omega
  have eq := same_wt (f:=fun x => !G i x) (g:=fun x => H i (p x)) nd (by omega)
  obtain ⟨e,m'⟩ := m i
  let v := e.symm (p i)
  have pin : H i (p i) = true := nd i (by simp [g.diag])
  have a : G i v = true := by
    have b := m'.2 i v
    rw [keep g, m'.1 i ri] at b
    unfold v at b ⊢
    rwa [e.apply_symm_apply, (h.lc_simple (p i)).symm, keep h, h.symm (p i) i, pin] at b
  have b := congrFun eq v
  simp only [a,Bool.not_true] at b
  have u := (m v).degree ri
  rw [deg_fixed ((h.symm _ _).trans b.symm)] at u
  have vi : i ≠ v := by intro vi; have z := g.diag i; rw [vi] at z a; exact Bool.noConfusion (a.symm.trans z)
  have f := parity_eq g vi a
  have t := parity_eq g (Ne.symm vi) ((g.symm _ _).trans a)
  have f' := m'.degree v
  simp only [v, Equiv.apply_symm_apply, deg_fixed (h.diag _)] at f'
  have z := parity_eq h (i:=p i) (j:=i)
    (by intro hh; rw [hh, h.diag] at pin; contradiction) ((h.symm _ _).trans pin)
  have w := (m i).degree ri
  rw [deg_fixed (g.diag i)] at w
  unfold v at f t u
  omega
end LC

/-! ## Twins -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → Bool} {i j a b c d : V} {G H : Graph V}

theorem three {s : V → Bool} (a b c : V) (ha : s a = true) (hb : s b = true)
    (hc : s c = true) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ wt s := by
  have t : wt (fun x => ((false || decide (x = a)) || decide (x = b)) || decide (x = c)) ≤ wt s := by
    apply wt_le
    intro x hx
    simp only [Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at hx
    rcases hx with (rfl|rfl)|rfl <;> assumption
  rw [add_one _ c (by simp [Ne.symm ac,Ne.symm bc]), add_one _ b (by simp [Ne.symm ab]),
      add_one _ a rfl] at t
  omega

theorem missing {s t : V → Bool} (a b c d : V)
    (sa : s a = false) (sb : s b = false) (sc : s c = false) (sd : s d = false)
    (ta : t a = true) (tb : t b = true) (tc : t c = true) (td : t d = true)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (sub : ∀ x, s x = true → t x = true) : wt s + 4 ≤ wt t := by
  have q : wt (fun x => (((s x || decide (x = a)) || decide (x = b)) ||
      decide (x = c)) || decide (x = d)) ≤ wt t := by
    apply wt_le
    intro x hx
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hx
    rcases hx with (((h|rfl)|rfl)|rfl)|rfl
    · exact sub _ h
    all_goals assumption
  rw [add_one _ d (by simp [sd,Ne.symm ad,Ne.symm bd,Ne.symm cd]),
      add_one _ c (by simp [sc,Ne.symm ac,Ne.symm bc]), add_one _ b (by simp [sb,Ne.symm ab]),
      add_one _ a sa] at q
  exact q

omit [Fintype V] in
theorem cross (g : Simple G) (a1 : G i a = true) (a2 : G i b = true)
    (a3 : G i c = true) (a4 : G i d = true)
    (ab : a ≠ b) (cd : c ≠ d) (tw : G a = G b) (tw' : lc G i c = lc G i d) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G a c = G a d ∧
      lc G i c a = !(G a c) ∧ lc G i c b = !(G a c) := by
  have c0 : G a b = false := (congrFun tw b).trans (g.diag b)
  have d0 : lc G i c d = false := (congrFun tw' d).trans ((g.lc_simple i).diag d)
  have d1 : G c d = true := by simpa [lc,cd,a3,a4] using d0
  have diff : ∀ x y, G x = G y → G i y = true → x = c → y ≠ c → y ≠ d → False := by
    intro x y t e h u w
    subst x
    have f : G c y = false := (congrFun t y).trans (g.diag y)
    have l : G d y = true := by rw [g.symm d y, ←congrFun t d, d1]
    have y1 := congrFun tw' y
    simp [lc,Ne.symm u,Ne.symm w,f,l,a3,a4,e] at y1
  have dis : ∀ x y, G x = G y → G i y = true → x ≠ y → x ≠ c ∧ x ≠ d := by
    intro x y t e n
    have xy : G x y = false := (congrFun t y).trans (g.diag y)
    constructor
    · intro hx
      subst x
      have nd : y ≠ d := by intro z; rw [z,d1] at xy; contradiction
      exact diff _ _ t e rfl (Ne.symm n) nd
    · intro hx
      subst x
      have nc : y ≠ c := by intro z; rw [z,g.symm d c,d1] at xy; contradiction
      have eq := congrFun tw' y
      have yc : G c y = true := by rw [g.symm c y, ←congrFun t c, g.symm d c, d1]
      simp [lc,n,Ne.symm nc,a3,a4,e,yc,xy] at eq
  have ⟨ac,ad⟩ := dis a b tw a2 ab
  have ⟨bc,bd⟩ := dis b a tw.symm a1 (Ne.symm ab)
  have f : G a c = G a d := by
    have u := congrFun tw' a
    simpa [lc,a3,a4,a1,Ne.symm ac,Ne.symm ad,g.symm c a,g.symm d a] using u
  refine ⟨ac,ad,bc,bd,f,?_,?_⟩
  · simp [lc,Ne.symm ac,a1,a3,g.symm c a]
  · simp [lc,Ne.symm bc,a2,a3,g.symm c b,←congrFun tw c]

theorem twin_obstruction (g : Simple G) (a1 : G i a = true) (a2 : G i b = true)
    (a3 : G i c = true) (a4 : G i d = true)
    (ab : a ≠ b) (cd : c ≠ d) (tw : G a = G b) (tw' : lc G i c = lc G i d)
    (eq : deg G a = deg (lc G i) c)
    (sub : ∀ x, G a x = true → x = i ∨ G i x = true)
    (sub' : ∀ x, lc G i c x = true → x = i ∨ G i x = true)
    (k : deg G i ≤ 5) : False := by
  obtain ⟨ac,ad,bc,bd,f,z,w⟩ := cross g a1 a2 a3 a4 ab cd tw tw'
  have g' := g.lc_simple i
  have ai : G a i = true := (g.symm a i).trans a1
  have ci : lc G i c i = true := by rw [g'.symm, keep g, a3]
  have ni : i ≠ a := by rintro rfl; simp [g.diag] at a1
  have nc : i ≠ c := by rintro rfl; simp [g.diag] at a3
  have nd : i ≠ d := by rintro rfl; simp [g.diag] at a4
  have nb : i ≠ b := by rintro rfl; simp [g.diag] at a2
  let t := fun x => G i x || decide (x = i)
  have bound : wt t ≤ 6 := by
    have tt := add_one (G i) i (g.diag _)
    unfold deg at k
    unfold t
    omega
  have qa : t a = true := by simp [t,a1]
  have qb : t b = true := by simp [t,a2]
  have qc : t c = true := by simp [t,a3]
  have qd : t d = true := by simp [t,a4]
  unfold deg at eq
  cases l : G a c
  · rw [l] at z w
    have up := missing a b c d (g.diag a) ((congrFun tw b).trans (g.diag b)) l
      (f.symm.trans l) qa qb qc qd ab ac ad bc bd cd (by
        intro x hx
        simp [t,or_comm]
        exact sub x hx)
    have lo := three i a b ci z w ni nb ab
    omega
  · rw [l] at z w
    have up := missing a b c d z w (g'.diag c) ((congrFun tw' d).trans (g'.diag d))
      qa qb qc qd ab ac ad bc bd cd (by
        intro x hx
        simp [t,or_comm]
        exact sub' x hx)
    have lo := three i c d ai l (f.symm.trans l) nc nd cd
    omega
end LC

/-! ## Recover -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → Bool} {i j a b y z : V} {G H : Graph V}

omit [Fintype V] [DecidableEq V] in
theorem Maps.colors {p : Equiv.Perm V} (e : Maps R G H p) (x : V) :
    R (p x) = R x := by
  cases u : R x
  · cases w : R (p x)
    · rfl
    have h := p.injective (e.1 (p x) w)
    rw [h] at w
    exact w.symm.trans u
  · rw [e.1 _ u, u]

omit [Fintype V] [DecidableEq V] in
theorem Maps.whole {p : Equiv.Perm V} (e : Maps R G H p) (ri : R i = true)
    (fg : G i = fun x => !R x) :
    H i = fun x => !R x := by
  funext x
  obtain ⟨t,rfl⟩ := p.surjective x
  have q := e.2 i t
  simp only [e.1 _ ri, fg, ←e.colors t] at q
  exact q.symm

omit [Fintype V] in
theorem forcing (h : Simple H) (a1 : H i y = true) (a2 : H i z = true)
    (full : lc H y i = lc H z i) : H y = H z ∧ lc H y y = lc H y z
    ∧ lc H z y = lc H z z := by
  have b1 := (h.symm _ _).trans a1
  have b2 := (h.symm _ _).trans a2
  have e : H y = H z := by
    funext x
    by_cases u : i = x
    · subst x; exact b1.trans b2.symm
    have t := congrFun full x
    simp only [lc,u,ne_eq, not_false_eq_true,decide_true,b1,b2,Bool.true_and] at t
    cases w : H i x <;> simp [w] at t <;> exact t
  have zy : H z y = false := (congrFun e y).symm.trans (h.diag _)
  have yz : H y z = false := (congrFun e z).trans (h.diag _)
  exact ⟨e,by rw [not_adj (h.diag _),not_adj yz,e],by rw [not_adj zy,not_adj (h.diag _),e]⟩

omit [Fintype V] [DecidableEq V] in
theorem Maps.pull {p : Equiv.Perm V} (e : Maps R G H p) (eq : H y = H z) :
    G (p.symm y) = G (p.symm z) := by
  funext x
  rw [e.2,e.2,p.apply_symm_apply,p.apply_symm_apply,eq]

theorem larger_absurd (g : Simple G) (h : Simple H) (d : Deck R G H)
    (ri : R i = true) (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (gt : deg H i < deg G i) : False := by
  have ne := Ne.symm (ne_of_lt gt)
  have f := nonsaturated g h d ri r k gt
  have all : G i = fun x => !R x := same_wt (restrict_row g h d ri ne) f
  obtain ⟨j,rj,ij⟩ := other r i
  have ij0 := (isolated g h d ri rj ij ne).1
  have free (x : V) (hx : G i x = true) (l : V) (rl : R l = true) (il : i ≠ l) :
      G x l = false := by
    have s := (isolated g h d ri rl il ne).2 x
    simpa [cm,g.symm x i,hx] using s
  have sub (x : V) (hx : G i x = true) (l : V) (a : G x l = true) :
      l = i ∨ G i l = true := by
    by_cases q : l = i
    · exact .inl q
    right
    simp only [all]
    cases w : R l
    · rfl
    exact (free x hx l w (Ne.symm q)).symm.trans a
  have ju (x : V) (hx : G i x = true) : lc G j x = G x :=
    not_adj ((g.symm j x).trans (free x hx j rj ij))
  obtain ⟨σ,m⟩ := d
  have n := needs g h ri σ m ne
  have u := n j (by simp [ij0])
  have v := n i (by simp [g.diag])
  obtain ⟨p,ep⟩ := m j
  obtain ⟨q,eq⟩ := m i
  have fp := ep.whole ri ((not_adj ((g.symm _ _).trans ij0)).trans all)
  have fq := eq.whole ri ((not_adj (g.diag i)).trans all)
  have ⟨_,tw,tw'⟩ := forcing h u v (fp.trans fq.symm)
  have s1 : R (σ j) = false := by simpa using restrict_row h g (show Deck R G H from ⟨σ,m⟩).symm ri ne.symm _ u
  have s2 : R (σ i) = false := by simpa using restrict_row h g (show Deck R G H from ⟨σ,m⟩).symm ri ne.symm _ v
  have a1 : G i (p.symm (σ j)) = true := by simp only [all]; rw [←ep.colors (p.symm _),p.apply_symm_apply,s1]; rfl
  have a2 : G i (p.symm (σ i)) = true := by simp only [all]; rw [←ep.colors (p.symm _),p.apply_symm_apply,s2]; rfl
  have a3 : G i (q.symm (σ j)) = true := by simp only [all]; rw [←eq.colors (q.symm _),q.apply_symm_apply,s1]; rfl
  have a4 : G i (q.symm (σ i)) = true := by simp only [all]; rw [←eq.colors (q.symm _),q.apply_symm_apply,s2]; rfl
  have tt := ep.pull tw
  rw [ju _ a1, ju _ a2] at tt
  have de := ep.degree (p.symm (σ j))
  have de' := eq.degree (q.symm (σ j))
  rw [p.apply_symm_apply,deg_fixed (h.diag _),deg_fixed ((g.symm j _).trans (free _ a1 j rj ij))] at de
  rw [q.apply_symm_apply, deg, deg,tw',not_adj (h.diag _)] at de'
  have al := forcing h u v (fp.trans fq.symm)
  rw [←al.1] at de'
  have ne' := σ.injective.ne (Ne.symm ij)
  refine twin_obstruction g a1 a2 a3 a4 (p.symm.injective.ne ne') (q.symm.injective.ne ne')
    tt (eq.pull tw') (de.trans de'.symm) (sub _ a1) ?_ (f.trans_le k)
  intro l hl
  by_cases z : G i l = true
  · exact .inr z
  have z0 : G i l = false := by simpa using z
  simp [lc,z0] at hl
  exact sub _ a3 _ hl

theorem labeled_degrees (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5) (ri : R i = true) :
    deg G i = deg H i := by
  rcases lt_trichotomy (deg G i) (deg H i) with a|a|a
  · exact (larger_absurd h g d.symm ri r k a).elim
  · exact a
  · exact (larger_absurd g h d ri r k a).elim
end LC

/-! ## Profiles -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → Bool} {G H : Graph V}

def col (R : V → Bool) (G : Graph V) (t : V) := fun i => R i && G i t
def Mult (b : V → Bool) := ∃ i j, i ≠ j ∧ b i = true ∧ b j = true
def oneCol (i : V) := fun j => decide (j = i)

omit [Fintype V] in
theorem clq {b c : V → Bool}
    (eq : ∀ i j, i ≠ j → (b i && b j) = (c i && c j)) (u : Mult b) : b = c := by
  obtain ⟨i,j,ij,x,y⟩ := u
  have t := eq i j ij
  simp only [x,y,Bool.true_and,eq_comm (a:=true),Bool.and_eq_true] at t
  funext l
  by_cases h : i = l
  · subst l; exact x.trans t.1.symm
  have q := eq i l h
  simpa [x,t.1] using q

def cost (f : (V → Bool) → ℕ) (b : V → Bool) :=
  ∑ i, if b i then f (oneCol i) else 0

theorem small {b : V → Bool} (u : ¬Mult b) (f : (V → Bool) → ℕ) :
    f b + cost (fun _ => f (fun _ => false)) b = f (fun _ => false) + cost f b := by
  by_cases v : ∃ i, b i = true
  · obtain ⟨i,t⟩ := v
    have eq : b = oneCol i := by
      funext x
      by_cases h : x = i
      · subst x; simp [oneCol,t]
      · have z : b x = false := by
          cases c : b x
          · rfl
          · exact (u ⟨x,i,h,c,t⟩).elim
        simp [oneCol,h,z]
    rw [eq]
    simp [cost,oneCol, Nat.add_comm]
  · have e : b = fun _ => false := by funext x; simpa using not_exists.mp v x
    simp [e,cost]

theorem weighted (ds : ∀ i, R i = true → deg G i = deg H i)
    (f : (V → Bool) → ℕ) : ∑ x, cost f (col R G x) = ∑ x, cost f (col R H x) := by
  unfold cost
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases t : R i
  · simp [col,t]
  have q (T : Graph V) : (∑ x, if col R T x i then f (oneCol i) else 0) =
      deg T i * f (oneCol i) := by
    have e (x : V) : (T i x).toNat = if T i x then 1 else 0 := by cases T i x <;> rfl
    simp only [col, t, Bool.true_and, deg, wt, e, ← Finset.sum_filter, Finset.sum_const,
      Nat.nsmul_eq_mul, Nat.mul_one]
  rw [q,q,ds i t]

theorem col_sum (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (f : (V → Bool) → ℕ) :
    ∑ x, f (col R G x) = ∑ x, f (col R H x) := by
  have ds := fun i (ri : R i = true) => labeled_degrees g h d r k ri
  have fixed := fun i j (ri : R i = true) (rj : R j = true) => fixed_graph g h d ri rj
  obtain ⟨p,m⟩ := d
  let f0 := fun _ : V → Bool => f (fun _ => false)
  have stat (x : V) :
      f (col R G x) + cost f0 (col R G x) + cost f (col R H (p x)) =
      f (col R H (p x)) + cost f0 (col R H (p x)) + cost f (col R G x) := by
    have eq (i j : V) (ij : i ≠ j) :
        (col R G x i && col R G x j) = (col R H (p x) i && col R H (p x) j) := by
      cases a : R i <;> cases b : R j <;> try simp [col,a,b]
      have z := (m x).edge a b
      rw [lc_entry ij,lc_entry ij,fixed _ _ a b] at z
      unfold cm at z
      rw [g.symm x i,g.symm x j,h.symm (p x) i,h.symm (p x) j] at z
      cases v : H i j
      · simpa only [v,Bool.false_xor] using z
      · simpa only [v,Bool.true_xor,Bool.not_not] using congrArg Bool.not z
    by_cases e : col R G x = col R H (p x)
    · rw [e]
    have l := small (b:=col R G x) (fun t => e (clq eq t)) f
    have w := small (b:=col R H (p x)) (fun t => e (clq (fun i j ij => (eq i j ij).symm) t).symm) f
    unfold f0
    omega
  have s := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun x _ => stat x)
  simp only [Finset.sum_add_distrib] at s
  have pp (F : (V → Bool) → ℕ) :
      ∑ x, F (col R H (p x)) = ∑ x, F (col R H x) := Equiv.sum_comp p (fun x => F (col R H x))
  rw [pp (cost f),pp f,pp (cost f0),weighted ds f,weighted ds f0] at s
  omega

end LC

/-! ## Align -/
namespace LC
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → Bool} {G H : Graph V}

omit [DecidableEq V] in
theorem perm_stat {W : Type} (a b : V → W)
    (e : ∀ f : W → ℕ, ∑ x, f (a x) = ∑ x, f (b x)) :
    ∃ p : Equiv.Perm V, ∀ x, a x = b (p x) := by
  classical
  have h (w : W) : Fintype.card {x // a x = w} = Fintype.card {x // b x = w} := by
    have t := e (fun v => if v = w then 1 else 0)
    simpa only [Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
      Nat.nsmul_eq_mul, Nat.mul_one] using t
  let p := fun w => Fintype.equivOfCardEq (h w)
  exact ⟨Equiv.ofFiberEquiv p,fun x => (Equiv.ofFiberEquiv_map p x).symm⟩

omit [DecidableEq V] in
theorem tag_sum {W : Type} (a b : V → W) (R : V → Bool)
    (e : ∀ f : W → ℕ, ∑ x, f (a x) = ∑ x, f (b x))
    (h : ∀ x, R x = true → a x = b x) (F : V ⊕ W → ℕ) :
    ∑ x, F (if R x then Sum.inl x else Sum.inr (a x)) =
    ∑ x, F (if R x then Sum.inl x else Sum.inr (b x)) := by
  have aux (x : V) :
      F (if R x then Sum.inl x else Sum.inr (a x)) + F (Sum.inr (b x)) =
      F (if R x then Sum.inl x else Sum.inr (b x)) + F (Sum.inr (a x)) := by
    cases q : R x
    · exact Nat.add_comm _ _
    · simp [h x q]
  have s := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun x _ => aux x)
  simp only [Finset.sum_add_distrib] at s
  have t := e (fun w => F (.inr w))
  rw [t] at s
  exact Nat.add_right_cancel s

def Aligned (R : V → Bool) (G H : Graph V) (p : Equiv.Perm V) : Prop :=
  (∀ i, R i = true → p i = i) ∧ ∀ i, R i = true → ∀ x, G i x = H i (p x)

theorem align (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5) :
    ∃ p, Aligned R G H p := by
  have l (x : V) (rx : R x = true) : col R G x = col R H x := by
    funext i
    cases t : R i
    · simp [col,t]
    · simp [col,t,fixed_graph g h d t rx]
  obtain ⟨p,e⟩ := perm_stat _ _ (tag_sum _ _ R (col_sum g h d r k) l)
  have fp (i : V) (ri : R i = true) : p i = i := by
    have t := e i
    cases v : R (p i) <;> simp [v,ri] at t
    exact t.symm
  refine ⟨p,fp,?_⟩
  intro i ri x
  cases v : R x
  · have t := e x
    cases w : R (p x) <;> simp [v,w] at t
    simpa [col,ri] using congrFun t i
  · rw [fp _ v, fixed_graph g h d ri v]

theorem one_free (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 1) : Iso R G H := by
  obtain ⟨p,a,b⟩ := align g h d r (by omega)
  exact ⟨p, a, fun x y => by
    by_cases c : x = y
    · subst y; simp [g.diag,h.diag]
    cases s : R x
    · cases t : R y
      · have l : wt (fun i => (false || decide (i = x)) || decide (i = y)) ≤ wt (fun i => !R i) := by
          apply wt_le
          intro i hi
          simp at hi
          rcases hi with rfl|rfl <;> simp_all
        rw [add_one _ y (by simp [Ne.symm c]),add_one _ x rfl] at l
        omega
      · rw [g.symm,h.symm,a y t,b _ t]
    · rw [a _ s,b _ s]⟩

end LC

/-! ## Frames -/
namespace LC
variable {V W : Type} [DecidableEq V] [DecidableEq W] {R : V → Bool} {G H : Graph V}
abbrev Free (R : V → Bool) := {i // ¬ R i = true}
abbrev Named (R : V → Bool) := {i // R i = true}
abbrev Frame (R : V → Bool) (W : Type) := W ≃ Free R

def part (e : Frame R W) (G : Graph V) : Graph W := fun x y => G (e x) (e y)
def row (e : Frame R W) (G : Graph V) (i : V) : W → Bool := fun x => G i (e x)
def Agree (e f : Frame R W) (G H : Graph V) := ∀ i, R i = true → row e G i = row f H i

omit [DecidableEq V] [DecidableEq W] in
theorem frame_inj (e : Frame R W) : Function.Injective (fun i => (e i).val) :=
  Subtype.val_injective.comp e.injective

theorem restrict_eq (e : Frame R W) (x y : W) :
    (decide ((e x).val ≠ (e y).val)) = decide (x ≠ y) := by
  simp [(frame_inj e).ne_iff]

omit [DecidableEq V] [DecidableEq W] in
theorem Simple.part_simple (g : Simple G) (e : Frame R W) : Simple (part e G) :=
  ⟨fun _ => g.diag _,fun _ _ => g.symm _ _⟩

omit [DecidableEq V] [DecidableEq W] in
theorem map_frames {p : Equiv.Perm V} (fix : ∀ i, R i = true → p i = i)
    (e : Frame R W) :
    ∃ f : Frame R W, ∀ x, (f x).val = p (e x) := by
  have col (x : V) : R (p x) = R x :=
    Maps.colors (G:=fun _ _ => false) (H:=fun _ _ => false) ⟨fix,fun _ _ => rfl⟩ x
  exact ⟨e.trans (Equiv.subtypeEquiv p (fun x => by rw [col])), fun _ => rfl⟩

omit [DecidableEq V] [DecidableEq W] in
theorem transport (e f : Frame R W) (h : Iso R G H) :
    ∃ p : Equiv.Perm W, (∀ i, R i = true → ∀ x, row e G i x = row f H i (p x)) ∧
    (∀ x y, part e G x y = part f H (p x) (p y)) := by
  obtain ⟨q,fix,eq⟩ := h
  obtain ⟨e',he⟩ := map_frames fix e
  let p := e'.trans f.symm
  have ee (x : W) : (f (p x)).val = q (e x) := by simp [p,he]
  exact ⟨p, fun i ri x => by rw [row,row,ee,eq,fix _ ri],fun x y => by rw [part,part,ee,ee,eq]⟩

omit [DecidableEq V] [DecidableEq W] in
theorem glue (g : Simple G) (h : Simple H) (fix : ∀ i j, R i = true → R j = true → G i j = H i j)
    (e f : Frame R W) (p : Equiv.Perm W)
    (a : ∀ i, R i = true → ∀ x, row e G i x = row f H i (p x))
    (b : ∀ x y, part e G x y = part f H (p x) (p y)) : Iso R G H := by
  let s := Equiv.sumCompl (fun i => R i = true)
  let q := s.symm.trans ((Equiv.sumCongr (Equiv.refl (Named R))
    (e.symm.trans (p.trans f))).trans s)
  have qi (i : V) (ri : R i = true) : q i = i := by simp [q,s,Equiv.sumCompl,ri]
  have qx (x : W) : q (e x).val = (f (p x)).val := by
    have u := (e x).property
    simp [q,s,Equiv.sumCompl,u]
  have can (x : V) : R x = true ∨ ∃ w, (e w).val = x := by
    by_cases r : R x = true
    · exact .inl r
    · exact .inr ⟨e.symm ⟨x,r⟩, by simp⟩
  refine ⟨q,qi,?_⟩
  intro x y
  rcases can x with rx|⟨i,rfl⟩ <;> rcases can y with ry|⟨j,rfl⟩
  · rw [qi _ rx,qi _ ry,fix _ _ rx ry]
  · rw [qi _ rx,qx]; exact a _ rx j
  · rw [qi _ ry,qx,g.symm,h.symm]; exact a _ ry i
  · rw [qx,qx]; exact b i j

variable [Fintype V] [Fintype W]

omit [DecidableEq V] in
theorem card_free (R : V → Bool) : Fintype.card (Free R) = wt (fun i => !R i) := by
  have h (x : V) : (!R x).toNat = if ¬ R x = true then 1 else 0 := by cases R x <;> rfl
  simp only [Free, Fintype.card_subtype, wt,h,←Finset.sum_filter,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

omit [DecidableEq W] [Fintype W] in
theorem align_frame (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (e : Frame R W) : ∃ f, Agree e f G H := by
  obtain ⟨p,fix,b⟩ := align g h d r k
  obtain ⟨f,t⟩ := map_frames fix e
  exact ⟨f,fun i ri => by funext x; rw [row,row,t,b i ri]⟩

omit [DecidableEq V] [DecidableEq W] in
theorem split_sum (e : Frame R W) (f : V → ℕ) :
    (∑ i : Named R, f i) + ∑ x, f (e x) = ∑ v, f v := by
  rw [Equiv.sum_comp e (fun i => f i.val)]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => R i = true) f

end LC

/-! ## Invariants -/
namespace LC
variable {V W : Type} [DecidableEq V] [DecidableEq W] {R : V → Bool} {G H : Graph V}
variable {e f : Frame R W}
def flip (T : Graph W) (p : W → Bool) : Graph W := fun x y =>
  T x y ^^ (decide (x ≠ y) && p x && p y)
def change (T : Graph W) (p : W → Bool) (u : W) := fun x => p x ^^ (p u && T u x)

omit [DecidableEq W] in
theorem row_eq {i : V} (g : Simple G) (ri : R i = true) (e : Frame R W) (u : W) :
    row e (lc G (e u)) i = change (part e G) (row e G i) u := by
  funext x
  have ne : i ≠ (e x).val := by
    intro t
    exact (e x).property (t ▸ ri)
  simp [row,lc,ne,change,part,g.symm (e u) i]

theorem part_eq (e : Frame R W) (G : Graph V) (v : V) :
    part e (lc G v) = flip (part e G) (row e G v) := by
  funext x y
  simp only [part,lc,flip,row,restrict_eq e x y]

variable [Fintype V] [Fintype W]
def mass (T : Graph W) := ∑ x, deg T x
def ordinary (T : Graph W) := ∑ u, mass (lc T u)
def signature (T : Graph W) (p : W → Bool) := ∑ u, wt (change T p u)

omit [DecidableEq V] [DecidableEq W] [Fintype V] in
theorem mass_eq (e f : Frame R W) (t : Iso R G H) :
    mass (part e G) = mass (part f H) := by
  obtain ⟨p,_,u⟩ := transport e f t
  have q (x : W) : deg (part e G) x = deg (part f H) (p x) := wt_eq p (u x)
  unfold mass
  simp only [q]
  exact Equiv.sum_comp p _

omit [DecidableEq W] in
theorem signature_eq (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) (i : V) (ri : R i = true) :
    signature (part e G) (row e G i) = signature (part f H) (row e G i) := by
  have fg := fun x y (rx : R x = true) (ry : R y = true) => fixed_graph g h d rx ry
  obtain ⟨σ,m⟩ := d
  let t (e : Frame R W) (G : Graph V) (v : V) := wt (row e (lc G v) i)
  have mm (v : V) : t e G v = t f H (σ v) := by
    obtain ⟨p,u,_⟩ := transport e f (m v)
    exact wt_eq p (u i ri)
  have z : ∑ v, t e G v = ∑ v, t f H v := by
    simp only [mm]
    exact Equiv.sum_comp σ (t f H)
  have fix (j : Named R) : t e G j = t f H j := by
    apply congrArg wt
    funext x
    have m1 : i ≠ (e x).val := fun u => (e x).property (u ▸ ri)
    have m2 : i ≠ (f x).val := fun u => (f x).property (u ▸ ri)
    have l1 := congrFun (a i ri) x
    have l2 := congrFun (a j j.property) x
    unfold row at l1 l2 ⊢
    simp only [lc,m1,m2,ne_eq,not_false_eq_true,decide_true,l1,l2,fg _ _ j.property ri]
  rw [←split_sum e _,←split_sum f (t f H)] at z
  simp only [fix] at z
  have u := Nat.add_left_cancel z
  simpa only [t, row_eq g ri, row_eq h ri, ←a _ ri, signature] using u

theorem balance (d : Deck R G H) (a : Agree e f G H) :
    (∑ i : Named R, mass (flip (part e G) (row e G i))) + ordinary (part e G) =
    (∑ i : Named R, mass (flip (part f H) (row e G i))) + ordinary (part f H) := by
  obtain ⟨σ,m⟩ := d
  let t (e : Frame R W) (G : Graph V) (v : V) := mass (part e (lc G v))
  have mm (v : V) : t e G v = t f H (σ v) := mass_eq e f (m v)
  have z : ∑ v, t e G v = ∑ v, t f H v := by
    simp only [mm]
    exact Equiv.sum_comp σ (t f H)
  rw [←split_sum e _,←split_sum f (t f H)] at z
  have u (j : Named R) : t f H j = mass (flip (part f H) (row e G j)) := by
    unfold t
    rw [part_eq, a _ j.property]
  have w (b : Frame R W) (A : Graph V) (x : W) : t b A (b x) = mass (lc (part b A) x) := by
    unfold t
    rw [part_eq]
    rfl
  simp only [u,w] at z
  simpa only [ordinary,t,part_eq] using z

end LC

/-! ## Colors -/
namespace LC
variable {V W : Type} [DecidableEq V] {R : V → Bool} {G H : Graph V}
variable {e f : Frame R W}

def palette (e : Frame R W) (G : Graph V) (x : W) := col R G (e x)
def addC (a b : V → Bool) := fun i => a i ^^ b i
def pivotColors (C : W → V → Bool) (T : Graph W) (u : W) (x : W) :=
  if T u x then addC (C u) (C x) else C x

omit [DecidableEq V] in
theorem agree_cols (a : Agree e f G H) : palette e G = palette f H := by
  funext x i
  unfold palette col
  cases t : R i
  · rfl
  · exact congrArg (fun v => true && v) (congrFun (a i t) x)

theorem palette_pivot (g : Simple G) (e : Frame R W) (u : W) :
    palette e (lc G (e u)) = pivotColors (palette e G) (part e G) u := by
  funext x i
  unfold palette col pivotColors
  cases r : R i
  · split <;> simp [addC,col,r]
  · have ne : i ≠ (e x).val := fun v => (e x).property (v ▸ r)
    simp only [lc,ne,ne_eq,not_false_eq_true,decide_true,Bool.true_and,
      g.symm (e u) i,part]
    cases q : G (e u) (e x) <;> simp [addC,col,r,Bool.xor_comm]

theorem palette_fixed [Fintype V] (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) (j : Named R) :
    palette e (lc G j) = palette f (lc H j) := by
  funext x i
  cases v : R i
  · simp [palette,col,v]
  have l1 := congrFun (a i v) x
  have l2 := congrFun (a j j.property) x
  unfold row at l1 l2
  have m1 : i ≠ (e x).val := fun u => (e x).property (u ▸ v)
  have m2 : i ≠ (f x).val := fun u => (f x).property (u ▸ v)
  simp only [palette,col,lc,m1,m2,ne_eq,not_false_eq_true,decide_true,l1,l2,
    fixed_graph g h d j.property v]

variable [Fintype W] [Fintype V]

noncomputable def freq (C : W → V → Bool) (c : V → Bool) : ℕ := by
  classical
  exact ∑ x, if C x = c then 1 else 0

omit [DecidableEq V] in
theorem freq_eq (e f : Frame R W) (d : Iso R G H) :
    freq (palette e G) = freq (palette f H) := by
  classical
  obtain ⟨p,hr,_⟩ := transport e f d
  have t (x : W) : palette e G x = palette f H (p x) := by
    funext i
    cases s : R i
    · simp [palette,col,s]
    · simpa [palette,col,s] using hr i s x
  funext c
  unfold freq
  simp only [t]
  exact Equiv.sum_comp p (fun x => if palette f H x = c then 1 else 0)

theorem match_colors (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) :
    ∃ p : Equiv.Perm W, ∀ u,
      freq (pivotColors (palette e G) (part e G) u) =
      freq (pivotColors (palette e G) (part f H) (p u)) := by
  have fi := palette_fixed g h d a
  obtain ⟨σ,m⟩ := d
  apply perm_stat (fun u => freq (pivotColors (palette e G) (part e G) u))
    (fun u => freq (pivotColors (palette e G) (part f H) u))
  intro F
  let t (e : Frame R W) (G : Graph V) (v : V) := F (freq (palette e (lc G v)))
  have mm (v : V) : t e G v = t f H (σ v) := congrArg F (freq_eq e f (m v))
  have z : ∑ v, t e G v = ∑ v, t f H v := by
    simp only [mm]; exact Equiv.sum_comp σ (t f H)
  rw [←split_sum e _,←split_sum f (t f H)] at z
  have l (j : Named R) : t e G j = t f H j := by simp only [t,fi j]
  simp only [l] at z
  have u := Nat.add_left_cancel z
  simpa only [t, palette_pivot g,palette_pivot h,←agree_cols a] using u

omit [DecidableEq V] in
theorem freq_support {C D : W → V → Bool} (a : freq C = freq D) (x : W) :
    ∃ y, D y = C x := by
  classical
  by_contra bad
  have ne := not_exists.mp bad
  have h : (0 : ℕ) < freq C (C x) := by
    unfold freq
    apply Finset.sum_pos'
    · intros; omega
    · exact ⟨x,Finset.mem_univ _,by simp⟩
  rw [a] at h
  simp [freq,ne] at h

def Separate (C : W → V → Bool) :=
  ∀ x y, x ≠ y →
    (∀ z, addC (C x) (C y) ≠ C z) ∧
    ∀ u v, u ≠ v → addC (C x) (C y) = addC (C u) (C v) →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

omit [DecidableEq V] in
theorem fresh_edge {C : W → V → Bool} {A B : Graph W} (a : Simple A) (b : Simple B)
    (s : Separate C) (p : Equiv.Perm W)
    (m : ∀ u, freq (pivotColors C A u) = freq (pivotColors C B (p u)))
    {x y : W} (xy : A x y = true) : B x y = true := by
  have n : x ≠ y := by rintro rfl; simp [a.diag] at xy
  obtain ⟨v,hv⟩ := freq_support (m x) y
  unfold pivotColors at hv
  rw [if_pos xy] at hv
  split at hv
  next w =>
    have ne : p x ≠ v := by rintro rfl; simp [b.diag] at w
    rcases (s x y n).2 (p x) v ne hv.symm with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy]; exact w
    · rw [hx,hy,b.symm]; exact w
  next => exact ((s x y n).1 v hv.symm).elim

theorem separated_reconstruct (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (e : Frame R W) (s : Separate (palette e G)) : Iso R G H := by
  obtain ⟨f,a⟩ := align_frame g h d r k e
  obtain ⟨p,m⟩ := match_colors g h d a
  have back (x : W) : freq (pivotColors (palette e G) (part f H) x) =
      freq (pivotColors (palette e G) (part e G) (p.symm x)) := by simpa using (m (p.symm x)).symm
  refine glue g h (fun _ _ r1 r2 => fixed_graph g h d r1 r2) e f (Equiv.refl _)
    (fun i ri x => congrFun (a i ri) x) ?_
  intro x y
  change part e G x y = part f H x y
  have u := fresh_edge (g.part_simple e) (h.part_simple f) s p m (x:=x) (y:=y)
  have v := fresh_edge (h.part_simple f) (g.part_simple e) s p.symm back (x:=x) (y:=y)
  cases b1 : part e G x y <;> cases b2 : part f H x y <;> simp [b1,b2] at u v ⊢

end LC

/-! ## UMCore -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A C : Graph W} {r : ℕ}
abbrev U (A C : Graph W) := Iso (fun _ => false) A C
def Respect {Z : Type} (f : Graph W → Z) := ∀ A C, U A C → f A = f C
def EqAug (A C : Graph W) (r : ℕ) :=
  ∀ f : Graph W → ℕ, Respect f →
    r * f A + ∑ x, f (lc A x) = r * f C + ∑ x, f (lc C x)


omit [Fintype W] [DecidableEq W] in
theorem trans {D : Graph W} (h : U A C) (q : U C D) : U A D := by
  obtain ⟨p,_,t⟩ := h
  obtain ⟨s,_,u⟩ := q
  exact ⟨p.trans s, by simp, fun x y => (t x y).trans (u _ _)⟩
omit [Fintype W] [DecidableEq W] in
theorem selfU (A : Graph W) : U A A := ⟨Equiv.refl _,by simp, fun _ _ => rfl⟩

theorem EqAug.sym (h : EqAug A C r) : EqAug C A r := fun f hf => (h f hf).symm

theorem EqAug.move (h : EqAug A C r) {D : Graph W} (q : U C D) : EqAug A D r := by
  intro f hf
  rw [h f hf,hf _ _ q]
  obtain ⟨p,hp⟩ := q
  have t (x : W) : f (lc C x) = f (lc D (p x)) := hf _ _ ⟨p,hp.complement x⟩
  simp only [t]
  exact congrArg _ (Equiv.sum_comp p (fun i => f (lc D i)))

def moment (k : ℕ) (T : Graph W) : ℕ := ∑ i, (deg T i)^k

omit [DecidableEq W] in
theorem moment_inv (k : ℕ) : Respect (moment (W:=W) k) := by
  rintro B D ⟨p,h⟩
  simp only [moment,h.degree]
  exact Equiv.sum_comp p (fun x => deg D x ^ k)

def bit (b : Bool) : ℤ := b.toNat
def vol (T : Graph W) := ∑ i, ∑ j, bit (T i j)
def sq (T : Graph W) := ∑ i, (∑ j, bit (T i j))^2

omit [DecidableEq W] in
theorem vol_cast (T : Graph W) : (moment 1 T : ℤ) = vol T := by
  simp [moment,vol,bit,deg,wt]

omit [DecidableEq W] in
theorem sq_cast (T : Graph W) : (moment 2 T : ℤ) = sq T := by
  simp [moment,sq,bit,deg,wt]

omit [DecidableEq W] in
theorem vol_inv : Respect (vol (W:=W)) := by
  intro B D e
  rw [←vol_cast,←vol_cast,moment_inv 1 _ _ e]

def drift (f : Graph W → ℤ) (T : Graph W) := ∑ i, f (lc T i)

theorem conservation (eq : EqAug A C r) {f : Graph W → ℤ} (k : ℕ)
    (h : ∀ T, (moment k T : ℤ) = f T) :
    drift f A - drift f C = r * (f C - f A) := by
  have t := congrArg Nat.cast (α:=ℕ) (β:=ℤ) (eq _ (moment_inv k))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,h] at t
  unfold drift
  rw [mul_sub]
  omega

def Both (T B : Graph W) :=
  ∃ x y, x ≠ y ∧ (lc T x ≠ T ∧ vol (lc T x) = vol B) ∧
    (lc T y ≠ T ∧ vol (lc T y) = vol B)

theorem opposite (eq : EqAug A C r) (ne : ¬ U A C) (lo : 2 ≤ r) :
    r ≤ Fintype.card W ∧ Both A C ∧ ∃ x, U (lc A x) C := by
  classical
  let test : Graph W → ℕ := fun X => if U X C then 1 else 0
  have ok : Respect test := by
    intro X Y z
    have iff : U X C ↔ U Y C := ⟨fun a => trans z.symm a, fun a => trans z a⟩
    simp only [test,iff]
  have e := eq test ok
  have a : test A = 0 := if_neg ne
  have b : test C = 1 := if_pos (selfU C)
  rw [a,b,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at e
  let P := fun x => U (lc A x) C
  let S := Finset.univ.filter P
  have v : S.card = r + ∑ x, test (lc C x) := by
    simpa only [S,P,test,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] using e
  have c : 1 < S.card := by omega
  have z := Finset.card_le_univ S
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp c
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have more (i : W) (u : P i) : lc A i ≠ A ∧ vol (lc A i) = vol C :=
    ⟨fun t => ne (t ▸ (show U (lc A i) C from u)),vol_inv _ _ u⟩
  exact ⟨by omega, ⟨x,y,xy,more x hx',more y hy'⟩,x,hx'⟩

omit [Fintype W] in
theorem neighbors {v : W} (e : lc A v ≠ A) :
    ∃ x y, x ≠ y ∧ A v x = true ∧ A v y = true := by
  by_contra b
  apply e
  funext x y
  have f : (decide (x ≠ y) && A v x && A v y) = false := by
    cases k : (decide (x ≠ y) && A v x && A v y)
    · rfl
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    exact (b ⟨x,y,k.1.1,k.1.2,k.2⟩).elim
  simp only [lc,f,Bool.xor_false]

theorem at_least_three (g : Simple A) {v : W} (e : lc A v ≠ A) : 3 ≤ Fintype.card W := by
  obtain ⟨x,y,xy,a,b⟩ := neighbors e
  have vx : v ≠ x := fun q => by subst x; simp [g.diag] at a
  have vy : v ≠ y := fun q => by subst y; simp [g.diag] at b
  have t := Finset.card_le_univ ({v,x,y} : Finset W)
  simpa [vx,vy,xy] using t

end LC.Shift

/-! ## UMPad -/
namespace LC.Shift
variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
variable {A C : Graph W} {r : ℕ}

def pad (X : Type) (A : Graph W) : Graph (W ⊕ X)
  | .inl i, .inl j => A i j
  | _, _ => false

omit [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X] in
theorem pad_simple (X : Type) (g : Simple A) : Simple (pad X A) := by
  constructor
  · rintro (x|x) <;> simp [pad,g.diag]
  · rintro (x|x) (y|y) <;> simp [pad]
    exact g.symm x y

omit [Fintype W] [Fintype X] in
theorem pad_left (X : Type) [DecidableEq X] (T : Graph W) (v : W) :
    lc (pad X T) (.inl v) = pad X (lc T v) := by
  funext i j
  cases i <;> cases j <;> simp [pad,lc]

omit [Fintype W] [Fintype X] in
theorem pad_right (T : Graph W) (v : X) : lc (pad X T) (.inr v) = pad X T := by
  funext i j
  cases i <;> cases j <;> simp [pad,lc]

omit [Fintype W] [DecidableEq W] in
theorem pad_respect (X : Type) (f : Graph (W ⊕ X) → ℕ) (h : Respect f) :
    Respect (fun T => f (pad X T)) := by
  rintro T S ⟨p,_,a⟩
  apply h
  refine ⟨Equiv.sumCongr p (Equiv.refl _),by simp,?_⟩
  rintro (x|x) (y|y) <;> simp [pad,a]

theorem pad_aug (eq : EqAug A C r) (l : Fintype.card X ≤ r) :
    EqAug (pad X A) (pad X C) (r - Fintype.card X) := by
  intro f hf
  have e := eq _ (pad_respect X _ hf)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [pad_left,pad_right,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  have t (v : ℕ) : (r - Fintype.card X) * v + Fintype.card X * v = r * v := by
    rw [← add_mul, Nat.sub_add_cancel l]
  have a := t (f (pad X A))
  have b := t (f (pad X C))
  omega

omit [DecidableEq W] in
theorem pad_vol (X : Type) [Fintype X] (T : Graph W) :
    vol (pad X T) = vol T := by
  simp [vol, Fintype.sum_sum_type,pad,bit]

omit [DecidableEq W] in
theorem pad_deg (X : Type) [Fintype X] (T : Graph W) (v : W) :
    deg (pad X T) (.inl v) = deg T v := by
  simp [deg,wt,Fintype.sum_sum_type,pad]

theorem pad_both (X : Type) [Fintype X] [DecidableEq X] (e : Both A C) :
    Both (pad X A) (pad X C) := by
  obtain ⟨x,y,hx,t,u⟩ := e
  have h (v : W) (l : lc A v ≠ A ∧ vol (lc A v) = vol C) :
      lc (pad X A) (.inl v) ≠ pad X A ∧ vol (lc (pad X A) (.inl v)) = vol (pad X C) := by
    rw [pad_left,pad_vol,pad_vol]
    refine ⟨fun q => l.1 ?_,l.2⟩
    funext i j
    exact congrFun (congrFun q (.inl i)) (.inl j)
  exact ⟨.inl x,.inl y,by simpa,h x t,h y u⟩

omit [DecidableEq W] in
theorem deg_lt (g : Simple A) (v : W) : deg A v < Fintype.card W := by
  have e : deg A v = (Finset.univ.filter fun x => A v x = true).card := by
    have dd (x : W) : (A v x).toNat = if A v x then 1 else 0 := by cases A v x <;> rfl
    simp [deg,wt,dd,← Finset.sum_filter]
  rw [e, ← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun f => ?_⟩
  have := f (Finset.mem_univ v)
  simp [g.diag] at this

structure Obstacle (T : Graph W) (u : W) (h : ℕ) : Prop where
  simple : Simple T
  order : Fintype.card W = 5
  upper : h ≤ 5
  floor : h = 0 → deg T u ≤ 2
  increases : vol T ≤ vol (lc T u)
  forward : Both T (lc T u)
  backward : Both (lc T u) T
  changed : lc T u ≠ T
  eq : EqAug T (lc T u) h

theorem make_obstacle (g : Simple A) (eq : EqAug A C r) (le : vol A ≤ vol C)
    (ne : ¬ U A C) (lo : 2 ≤ r) (n : Fintype.card W ≤ 5) :
    ∃ x : W, Obstacle (pad (Fin (5 - Fintype.card W)) A) (.inl x)
      (r - (5 - Fintype.card W)) := by
  obtain ⟨b,_,x,u⟩ := opposite eq ne lo
  have e := eq.move u.symm
  have z : ¬ U A (lc A x) := fun v => ne (trans v u)
  have d : lc A x ≠ A := fun t => z (t.symm ▸ (selfU A))
  have j := at_least_three g d
  let Y := Fin (5 - Fintype.card W)
  have yc : Fintype.card Y = 5 - Fintype.card W := Fintype.card_fin _
  have f := pad_both Y (opposite e z lo).2.1
  have q := pad_both Y (opposite e.sym (fun a => z a.symm) lo).2.1
  have m := pad_aug e (show Fintype.card Y ≤ r by omega)
  rw [yc,← pad_left] at m
  rw [← pad_left] at f q
  refine ⟨x,pad_simple _ g,?_,by omega,?_,?_,f,q,?_,m⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · intro h; rw [pad_deg]; have := deg_lt g x; omega
  · rw [pad_left,pad_vol,pad_vol,vol_inv _ _ u]
    exact le
  rw [pad_left]
  intro h; apply d
  funext i j
  exact congrFun (congrFun h (.inl i)) (.inl j)

end LC.Shift

/-! ## UMAxis -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W}

structure Axis (v x y z w : W) : Prop where
  card : Fintype.card W = 5
  vx : v ≠ x
  vy : v ≠ y
  vz : v ≠ z
  vw : v ≠ w
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w

omit [DecidableEq W] in
theorem Axis.zwSwap (s : Axis v x y z w) : Axis v x y w z :=
  ⟨s.card,s.vx,s.vy,s.vw,s.vz,s.xy,s.xw,s.xz,s.yw,s.yz,Ne.symm s.zw⟩

omit [DecidableEq W] in
theorem Axis.yzSwap (s : Axis v x y z w) : Axis v x z y w :=
  ⟨s.card,s.vx,s.vz,s.vy,s.vw,s.xz,s.xy,s.xw,Ne.symm s.yz,s.zw,s.yw⟩

omit [DecidableEq W] in
theorem Axis.xzSwap (s : Axis v x y z w) : Axis v z y x w :=
  ⟨s.card,s.vz,s.vy,s.vx,s.vw,Ne.symm s.yz,Ne.symm s.xz,s.zw,Ne.symm s.xy,s.yw,s.xw⟩

omit [DecidableEq W] in
theorem Axis.xySwap (s : Axis v x y z w) : Axis v y x z w :=
  ⟨s.card,s.vy,s.vx,s.vz,s.vw,Ne.symm s.xy,s.yz,s.yw,s.xz,s.xw,s.zw⟩

theorem Axis.full (s : Axis v x y z w) : Finset.univ = ({v,x,y,z,w} : Finset W) := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [s.card,s.vx,s.vy,s.vz,s.vw,s.xy,s.xz,s.xw,s.yz,s.yw,s.zw]

theorem Axis.sum_int (s : Axis v x y z w) (f : W → ℤ) :
    ∑ i, f i = f v + (f x + (f y + (f z + f w))) := by
  rw [s.full]
  simp [s.vx,s.vy,s.vz,s.vw,s.xy,s.xz,s.xw,s.yz,s.yw,s.zw]

theorem Axis.cases (s : Axis v x y z w) (a : W) :
    a = v ∨ a = x ∨ a = y ∨ a = z ∨ a = w := by
  have b := Finset.mem_univ a
  rw [s.full] at b
  simpa using b

theorem system_exists (g : Simple A) (order : Fintype.card W = 5) (e : lc A v ≠ A) :
    ∃ x y z w, Axis v x y z w ∧ A v x = true ∧ A v y = true := by
  obtain ⟨x,y,xy,a,b⟩ := neighbors e
  have vx : v ≠ x := fun t => by subst x; simp [g.diag] at a
  have vy : v ≠ y := fun t => by subst y; simp [g.diag] at b
  let S : Finset W := Finset.univ \ {v,x,y}
  have c : 1 < S.card := by
    unfold S
    rw [Finset.card_sdiff (Finset.subset_univ _)]
    simp [order,vx,vy,xy]
  obtain ⟨z,hz,w,hw,zw⟩ := Finset.one_lt_card.mp c
  simp [S] at hz hw
  exact ⟨x,y,z,w,⟨order,vx,vy,Ne.symm hz.1,Ne.symm hw.1,xy,Ne.symm hz.2.1,Ne.symm hw.2.1,
    Ne.symm hz.2.2,Ne.symm hw.2.2,zw⟩,a,b⟩

@[simp] theorem bit_f : bit false = 0 := rfl
@[simp] theorem bit_t : bit true = 1 := rfl
theorem bit_not (a : Bool) : bit (!a) = 1 - bit a := by cases a <;> simp
theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by cases a <;> simp
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b - 2 * bit a * bit b := by
  cases a <;> cases b <;> simp
theorem bit_sq (a : Bool) : bit a ^ 2 = bit a := by cases a <;> simp
theorem bit_cube (a : Bool) : bit a ^ 3 = bit a := by cases a <;> simp
theorem bit_fourth (a : Bool) : bit a ^ 4 = bit a := by cases a <;> simp
theorem bit_sixth (a : Bool) : bit a ^ 6 = bit a := by cases a <;> simp
theorem bit_fifth (a : Bool) : bit a ^ 5 = bit a := by cases a <;> simp
theorem bit_nonneg (a : Bool) : 0 ≤ bit a := by cases a <;> simp

theorem three_lower {r : ℕ} (o : Obstacle A v r) (s : Axis v x y z w)
    (a : A v x = true) (b : A v y = true) (c : A v z = true) : 1 ≤ r := by
  by_contra h
  have f := o.floor (by omega)
  have t : deg A v = 3 + (A v w).toNat := by
    unfold deg wt
    rw [s.full]
    simp [s.vx,s.vy,s.vz,s.vw,s.xy,s.xz,s.xw,s.yz,s.yw,s.zw,o.simple.diag,a,b,c]
    omega
  omega

end LC.Shift

/-! ## UMTinyBase -/
namespace LC
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
  {R : V → Bool} {G H : Graph V} {e f : Frame R W}

def Smaller (A B : Graph W) : Prop :=
  ordinary A ≤ ordinary B + 2 ∧ ∀ p, signature A p = signature B p →
    mass (flip A p) + 2 ≤ mass (flip B p)

def Fits (A B : Graph W) : Prop :=
  ∃ q : Equiv.Perm W, (∀ x y, A x y = B (q x) (q y)) ∧
    ∀ p, signature A p = signature B p → ∀ x, p x = p (q x)

def Test (A B : Graph W) := Smaller A B ∨ Smaller B A ∨ Fits A B

theorem nonsmaller (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) (r : 2 ≤ wt R) : ¬Smaller (part e G) (part f H) := by
  intro t
  have z (i : Named R) := t.2 _ (signature_eq g h d a i i.property)
  have sl := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => z j)
  have eq : Fintype.card (Named R) = wt R := by
    have dd (x : V) : (R x).toNat = if R x then 1 else 0 := by cases R x <;> rfl
    simp only [Named, Fintype.card_subtype, wt,dd,←Finset.sum_filter,
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,eq,Nat.nsmul_eq_mul] at sl
  have v := balance d a
  have u := t.1
  omega

theorem test_suffices (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (e : Frame R W) (t : ∀ A B : Graph W, Simple A → Simple B → Test A B) :
    Iso R G H := by
  obtain ⟨f,ag⟩ := align_frame g h d r k e
  rcases t _ _ (g.part_simple e) (h.part_simple f) with l|l|⟨p,hp,eq⟩
  · exact (nonsmaller g h d ag r l).elim
  · exact (nonsmaller h g d.symm (e:=f) (f:=e) (fun i hi => (ag _ hi).symm) r l).elim
  apply glue g h (fun _ _ ri rj => fixed_graph g h d ri rj) e f p _ hp
  intro i ri x
  rw [←ag i ri]
  exact eq _ (signature_eq g h d ag i ri) _

omit [DecidableEq W] in
theorem fit_refl (A : Graph W) : Fits A A :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩

namespace Pencil
open Shift

theorem to_bit (a : Bool) : (a.toNat : ℤ) = bit a := rfl

theorem le_one (a : Bool) : bit a ≤ 1 := by cases a <;> simp
theorem inject {a b : Bool} (e : bit a = bit b) : a = b := by
  have t (v : Bool) : bit v = 1 ↔ v = true := by cases v <;> simp
  exact Bool.eq_iff_iff.mpr (by rw [← t,← t,e])

theorem different {a b : Bool} (e : a ≠ b) : bit a + bit b = 1 := by
  have h := bit_nonneg a
  have k := bit_nonneg b
  have m := le_one a
  have n := le_one b
  have d : bit a ≠ bit b := fun t => e (inject t)
  omega

def touches (a x y : Bool) := bit (a && (x || y))
def contained (a x y : Bool) := bit (a && x && y)

theorem bit_or (x y : Bool) : bit (x || y) = bit x + bit y - bit x * bit y := by
  cases x <;> simp

theorem hit_delta (a b x y : Bool) :
    touches b x y - touches a x y ≤ bit b ∧
    touches b x y - touches a x y ≤ 1 - bit a := by
  unfold touches
  cases x || y
  · simp only [Bool.and_false,bit_f]
    have := bit_nonneg b
    have := le_one a
    constructor <;> omega
  have := bit_nonneg a
  have := le_one b
  simp only [Bool.and_true]
  constructor <;> omega

theorem signature_bound {s t j l h k : ℤ} (e : s < t)
    (sig : h - 3 * j = k - 3 * l)
    (b1 : k - h ≤ t) (b2 : k - h ≤ 3 - s)
    :
    s - 2 * j < t - 2 * l := by omega

abbrev Tri := Fin 3
variable {x y z : Tri} {A B : Graph Tri}

structure Trio (x y z : Tri) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

theorem Trio.full (s : Trio x y z) : (Finset.univ : Finset Tri) = {x,y,z} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [s.xy,s.xz,s.yz,Tri]

theorem Trio.sum {D : Type} [AddCommMonoid D] (s : Trio x y z) (f : Tri → D) :
    ∑ i, f i = f x + (f y + f z) := by
  rw [s.full]
  simp [s.xy,s.xz,s.yz]

theorem Trio.all (s : Trio x y z) (a : Tri) : a = x ∨ a = y ∨ a = z := by
  have p := Finset.mem_univ a
  rw [s.full] at p
  simpa using p

theorem Trio.edge_ext (s : Trio x y z) (g : Simple A) (h : Simple B)
    (t : A x y = B x y) (u : A x z = B x z) (v : A y z = B y z) : A = B := by
  funext i j
  have f (k : Tri) : A x k = B x k := by
    rcases s.all k with rfl|rfl|rfl
    · rw [g.diag,h.diag]
    · exact t
    exact u
  have q (k : Tri) : A y k = B y k := by
    rcases s.all k with rfl|rfl|rfl
    · rw [g.symm,h.symm,t]
    · rw [g.diag,h.diag]
    exact v
  rcases s.all i with rfl|rfl|rfl
  · exact f j
  · exact q j
  rw [g.symm,h.symm]
  rcases s.all j with rfl|rfl|rfl
  · exact f _
  · exact q _
  rw [g.diag,h.diag]

def edgeCount (A : Graph Tri) (x y z : Tri) := bit (A x y) + bit (A x z) + bit (A y z)

def hitSum (A : Graph Tri) (p : Tri → Bool) (x y z : Tri) :=
  touches (A x y) (p x) (p y) + touches (A x z) (p x) (p z) + touches (A y z) (p y) (p z)

def J (A : Graph Tri) (p : Tri → Bool) (x y z : Tri) :=
  contained (A x y) (p x) (p y) + contained (A x z) (p x) (p z) + contained (A y z) (p y) (p z)

set_option maxHeartbeats 1200000
theorem Trio.sig (s : Trio x y z) (g : Simple A) (p : Tri → Bool) :
    (signature A p : ℤ) = 3 * wt p + hitSum A p x y z - 3 * J A p x y z := by
  simp only [signature,wt,s.sum,change, Nat.cast_add,to_bit,
    g.diag,g.symm y x,g.symm z x,g.symm z y,touches,hitSum,J,contained,
    Bool.and_false,Bool.xor_false,bit_xor,bit_and,bit_or]
  ring

theorem Trio.flipped (s : Trio x y z) (g : Simple A) (p : Tri → Bool) :
    (mass (flip A p) : ℤ) = 2 * (edgeCount A x y z - 2 * J A p x y z +
      bit (p x) * bit (p y) + bit (p x) * bit (p z) + bit (p y) * bit (p z)) := by
  simp only [mass,deg,wt,s.sum,flip, Nat.cast_add,to_bit,
    g.diag,g.symm y x,g.symm z x,g.symm z y,J,contained,edgeCount,
    s.xy,Ne.symm s.xy,s.xz,Ne.symm s.xz,s.yz,Ne.symm s.yz,ne_eq,not_false_eq_true,decide_true,
    not_true_eq_false,decide_false,Bool.true_and,Bool.false_and,Bool.xor_false,bit_xor,bit_and,bit_f]
  ring

end Pencil
end LC

/-! ## UMTinyCount -/
namespace LC.Pencil
open Shift
variable {x y z : Tri} {A B : Graph Tri}
set_option maxHeartbeats 1200000


/-- For a graph on three vertices the single pivot sum counts the original
edges three times, adds every fork, and subtracts six per triangle. -/
def pivotEdges (a b c : Bool) :=
  3 * (bit a + bit b + bit c) + bit a * bit b + bit a * bit c + bit b * bit c
    - 6 * bit a * bit b * bit c

theorem Trio.pivot_count (s : Trio x y z) (g : Simple A) :
    (ordinary A : ℤ) = 2 * pivotEdges (A x y) (A x z) (A y z) := by
  simp only [ordinary,mass,deg,wt,s.sum,lc, Nat.cast_add,to_bit,
    g.diag,g.symm y x,g.symm z x,g.symm z y,pivotEdges,
    s.xy,Ne.symm s.xy,s.xz,Ne.symm s.xz,s.yz,Ne.symm s.yz,ne_eq,not_false_eq_true,decide_true,
    not_true_eq_false,decide_false,Bool.true_and,Bool.false_and,Bool.and_false,
    Bool.xor_false,Bool.false_xor,bit_xor,bit_and,bit_f]
  ring

/-- The upper slack is the indicator of at most one edge plus four
times the indicator of a triangle. -/
theorem pivot_upper (a b c : Bool) :
    pivotEdges a b c ≤ 3 * (bit a + bit b + bit c) + 1 := by
  have e : 3 * (bit a + bit b + bit c) + 1 - pivotEdges a b c =
      bit (!a && !b) + bit (a && !b && !c) + bit (!a && b && !c) +
      4 * bit (a && b && c) := by
    simp only [pivotEdges,bit_not,bit_and]
    ring
  have h1 := bit_nonneg (!a && !b)
  have h2 := bit_nonneg (a && !b && !c)
  have h3 := bit_nonneg (!a && b && !c)
  have h4 := bit_nonneg (a && b && c)
  omega

theorem pivot_lower (a b c : Bool) :
    3 * (bit a + bit b + bit c) ≤ pivotEdges a b c ∨ 6 ≤ pivotEdges a b c := by
  have e : pivotEdges a b c - 3 * (bit a + bit b + bit c) =
      bit (a && b && !c) + bit (a && !b && c) + bit (!a && b && c) -
      3 * bit (a && b && c) := by
    simp only [pivotEdges,bit_not,bit_and]
    ring
  have h1 := bit_nonneg (a && b && !c)
  have h2 := bit_nonneg (a && !b && c)
  have h3 := bit_nonneg (!a && b && c)
  cases h : a && b && c
  · rw [h,bit_f] at e
    left; omega
  simp only [Bool.and_eq_true] at h
  rw [h.1.1,h.1.2,h.2]
  right
  simp only [pivotEdges,bit_t]
  omega

theorem Trio.smaller (s : Trio x y z) (g : Simple A) (h : Simple B)
    (e : edgeCount A x y z < edgeCount B x y z) : Smaller A B := by
  constructor
  · have t := s.pivot_count g
    have u := s.pivot_count h
    have i := pivot_upper (A x y) (A x z) (A y z)
    have j := pivot_lower (B x y) (B x z) (B y z)
    have l1 := le_one (B x y)
    have l2 := le_one (B x z)
    have l3 := le_one (B y z)
    unfold edgeCount at e
    omega
  · intro p q
    have a := s.sig g p
    have b := s.sig h p
    have i := hit_delta (A x y) (B x y) (p x) (p y)
    have j := hit_delta (A x z) (B x z) (p x) (p z)
    have l := hit_delta (A y z) (B y z) (p y) (p z)
    have t : edgeCount A x y z - 2 * J A p x y z < edgeCount B x y z - 2 * J B p x y z := by
      apply signature_bound (h:=hitSum A p x y z) (k:=hitSum B p x y z) e
      · omega
      · unfold hitSum edgeCount; omega
      · unfold hitSum edgeCount; omega
    have r := s.flipped g p
    have v := s.flipped h p
    omega

end LC.Pencil

/-! ## UMTinyEqual -/
namespace LC.Pencil
open Shift
variable {x y z : Tri} {A B : Graph Tri}
set_option maxHeartbeats 1200000


theorem Trio.reversal (s : Trio x y z) : Trio z y x :=
  ⟨Ne.symm s.yz,Ne.symm s.xz,Ne.symm s.xy⟩

theorem Trio.turn (s : Trio x y z) : Trio y x z :=
  ⟨Ne.symm s.xy,s.yz,s.xz⟩

/-- Once the common edge position is fixed, the other two edges are
interchanged. The row contribution then factors as a product. -/
theorem Trio.common (s : Trio x y z) (g : Simple A) (h : Simple B)
    (len : edgeCount A x y z = edgeCount B x y z)
    (yz : A y z = B y z) : Fits A B := by
  unfold edgeCount at len
  rw [yz] at len
  by_cases xy : A x y = B x y
  · have xz : A x z = B x z := by rw [xy] at len; exact inject (by omega)
    rw [s.edge_ext g h xy xz yz]
    exact fit_refl B
  have dx : bit (A x y) ≠ bit (B x y) := fun q => xy (inject q)
  have b1 := bit_nonneg (A x z)
  have b2 := bit_nonneg (B x z)
  have b3 := le_one (A x z)
  have b4 := le_one (B x z)
  have sum := different xy
  have yx : B x y = A x z := inject (by omega)
  have zx : B x z = A x y := inject (by omega)
  let p := Equiv.swap y z
  have px : p x = x := Equiv.swap_apply_of_ne_of_ne s.xy s.xz
  have py : p y = z := Equiv.swap_apply_left _ _
  have pz : p z = y := Equiv.swap_apply_right _ _
  let D := fun i j => B (p i) (p j)
  have hh : Simple D := ⟨fun _ => h.diag _,fun _ _ => h.symm _ _⟩
  have f : A = D := by
    apply s.edge_ext g hh
    · unfold D; rw [px,py,zx]
    · unfold D; rw [px,pz,yx]
    · unfold D; rw [py,pz,h.symm z y,yz]
  refine ⟨p,fun i j => congrFun (congrFun f i) j,?_⟩
  intro t ht i
  have e : ((signature A t : ℤ) - signature B t) =
      (bit (A x y) - bit (B x y)) * (bit (t y) - bit (t z)) * (1 - 4 * bit (t x)) := by
    rw [s.sig g,s.sig h]
    simp only [hitSum,J,touches,contained,yz,yx,zx,bit_and,bit_or]
    ring
  rw [ht, sub_self,eq_comm,mul_eq_zero,mul_eq_zero] at e
  have q : t y = t z := inject (by omega)
  rcases s.all i with rfl|rfl|rfl
  · rw [px]
  · rw [py,q]
  · rw [pz,q]

theorem Trio.same_size (s : Trio x y z) (g : Simple A) (h : Simple B)
    (t : edgeCount A x y z = edgeCount B x y z) : Fits A B := by
  by_cases a : A y z = B y z
  · exact s.common g h t a
  by_cases b : A x z = B x z
  · apply s.turn.common g h _ b
    unfold edgeCount at t ⊢
    rw [g.symm y x,h.symm y x]
    omega
  by_cases c : A x y = B x y
  · apply s.reversal.common g h
    · unfold edgeCount at t ⊢
      rw [g.symm z y,h.symm z y,g.symm z x,h.symm z x,g.symm y x,h.symm y x]
      omega
    · rw [g.symm y x,h.symm y x,c]
  -- Three unequal positions would make the sum of the two sizes odd.
  have h1 := different a
  have h2 := different b
  have h3 := different c
  unfold edgeCount at t
  omega

theorem test_three (A B : Graph Tri) (a : Simple A) (b : Simple B) : Test A B := by
  have t : Trio 0 1 2 := by
    constructor <;> intro u <;> have e := congrArg Fin.val u <;> simp [Tri] at e
  rcases lt_trichotomy (edgeCount A 0 1 2) (edgeCount B 0 1 2) with l|e|l
  · exact .inl (t.smaller a b l)
  · exact .inr (.inr (t.same_size a b e))
  exact .inr (.inl (t.smaller b a l))

end LC.Pencil

/-! ## UMTiny -/
namespace LC.Pencil
open Shift
variable {A B : Graph (Fin 2)}
theorem pair_sig (g : Simple A) (p : Fin 2 → Bool) :
    (signature A p : ℤ) = 2 * wt p +
      touches (A 0 1) (p 0) (p 1) - 3 * contained (A 0 1) (p 0) (p 1) := by
  simp only [signature,wt,Fin.sum_univ_two,change,Nat.cast_add,to_bit,
    g.diag,g.symm 1 0,touches,contained,Bool.and_false,Bool.xor_false,bit_xor,bit_and,bit_or]
  ring

theorem pair_flip (g : Simple A) (p : Fin 2 → Bool) :
    (mass (flip A p) : ℤ) = 2 * (bit (A 0 1) - 2 * contained (A 0 1) (p 0) (p 1) +
      bit (p 0) * bit (p 1)) := by
  have k : (0 : Fin 2) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  simp only [mass,deg,wt,Fin.sum_univ_two,flip,Nat.cast_add,to_bit,
    g.diag,g.symm 1 0,contained,k,Ne.symm k,ne_eq,not_false_eq_true,decide_true,
    not_true_eq_false,decide_false,Bool.true_and,Bool.false_and,Bool.xor_false,bit_xor,bit_and,bit_f]
  ring

theorem pair_count (g : Simple A) : (ordinary A : ℤ) = 4 * bit (A 0 1) := by
  simp only [ordinary,mass,deg,wt,Fin.sum_univ_two,lc,Nat.cast_add,to_bit,
    g.diag,g.symm 1 0,ne_eq,not_true_eq_false,decide_false,Bool.false_and,Bool.and_false,
    Bool.xor_false,bit_f]
  ring

theorem pair_smaller (g : Simple A) (h : Simple B) (e : bit (A 0 1) < bit (B 0 1)) : Smaller A B := by
  constructor
  · have := pair_count g
    have := pair_count h
    omega
  intro p t
  have a := pair_sig g p
  have b := pair_sig h p
  have u := pair_flip g p
  have v := pair_flip h p
  have q := hit_delta (A 0 1) (B 0 1) (p 0) (p 1)
  have l : bit (A 0 1) - 2 * contained (A 0 1) (p 0) (p 1) <
      bit (B 0 1) - 2 * contained (B 0 1) (p 0) (p 1) := by
    apply signature_bound (h:=touches (A 0 1) (p 0) (p 1)) (k:=touches (B 0 1) (p 0) (p 1)) e
    · omega
    · exact q.1
    · omega
  omega

theorem test_two (A B : Graph (Fin 2)) (g : Simple A) (h : Simple B) : Test A B := by
  rcases lt_trichotomy (bit (A 0 1)) (bit (B 0 1)) with l|e|l
  · exact .inl (pair_smaller g h l)
  · have eq : A = B := by
      funext i j
      by_cases t : i = j
      · rw [t,g.diag,h.diag]
      have f : A 0 1 = B 0 1 := inject e
      have u : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
      rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact f
      rw [g.symm,h.symm,f]
    rw [eq]
    exact .inr (.inr (fit_refl B))
  exact .inr (.inl (pair_smaller h g l))

end LC.Pencil

namespace LC
open Pencil
theorem bound_three : Bound 3 := by
  intro V _ _ R G H r k g h d
  by_cases one : wt (fun x => !R x) ≤ 1
  · exact one_free g h d r one
  by_cases two : wt (fun x => !R x) = 2
  · exact test_suffices g h d r (by omega)
      (Fintype.equivOfCardEq (by rw [card_free,Fintype.card_fin,two])) test_two
  · have t : wt (fun x => !R x) = 3 := by omega
    exact test_suffices g h d r (by omega)
      (Fintype.equivOfCardEq (by rw [card_free,Fintype.card_fin,t])) test_three

end LC

/-! ## Reduction -/
namespace LC
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable {G H : Graph V} {R : V → Bool} {e f : Frame R W}

/-- Simultaneous isomorphism of a coloured graph. The colour type can be large. -/
def Ciso {C : Type} (b c : W → C) (A B : Graph W) :=
  ∃ p : Equiv.Perm W, (∀ x, b x = c (p x)) ∧ ∀ x y, A x y = B (p x) (p y)

/-- An observable on coloured graphs, with no dependence on their numbering. -/
def Obs {C : Type} (F : (W → C) → Graph W → ℕ) :=
  ∀ b c A B, Ciso b c A B → F b A = F c B

def actColor (C : W → V → Bool) (z : V → Bool) (i : V) (x : W) :=
  if C x i then addC (C x) z else C x

def Score (R : V → Bool) (C : W → V → Bool) (z : V → V → Bool)
    (T : Graph W) (F : (W → V → Bool) → Graph W → ℕ) :=
  (∑ i : Named R, F (actColor C (z i) i) (flip T (fun x => C x i))) +
   ∑ x, F (pivotColors C T x) (lc T x)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem Obs.respects {F : (W → V → Bool) → Graph W → ℕ} (hf : Obs F)
    (e f : Frame R W) (d : Iso R G H) :
    F (palette e G) (part e G) = F (palette f H) (part f H) := by
  obtain ⟨p,hr,hp⟩ := transport e f d
  apply hf
  refine ⟨p,?_,hp⟩
  intro x
  funext i
  cases s : R i
  · simp [palette,col,s]
  · simpa [palette,col,s] using hr i s x

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem palette_labeled (g : Simple G) (e : Frame R W) (i : Named R) :
    palette e (lc G i) = actColor (palette e G) (col R G i) i := by
  funext x j
  have ep := (e x).property
  have ip := i.property
  by_cases t : R j = true
  · have ne : j ≠ (e x).val := fun h => ep (h ▸ t)
    cases h : G i (e x) <;>
      simp [palette,col,lc,actColor,addC,t,ne,ip,h,g.symm i j]
  · simp [palette,col,actColor,addC,t]
    split <;> simp [addC,col,t]

theorem score_eq (g : Simple G) (e : Frame R W) (F : (W → V → Bool) → Graph W → ℕ) :
    Score R (palette e G) (col R G) (part e G) F =
      ∑ v, F (palette e (lc G v)) (part e (lc G v)) := by
  rw [← split_sum e (fun v => F (palette e (lc G v)) (part e (lc G v)))]
  unfold Score
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have t : (fun x => palette e G x i) = row e G i := by
      funext x; simp [row,palette,col,i.property]
    rw [palette_labeled g,part_eq,t]
  · apply Finset.sum_congr rfl
    intro x _
    rw [palette_pivot g,part_eq]
    rfl

theorem score_agree (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) (F : (W → V → Bool) → Graph W → ℕ) (hf : Obs F) :
    Score R (palette e G) (col R G) (part e G) F =
    Score R (palette e G) (col R G) (part f H) F := by
  have z (i : Named R) : col R G i = col R H i := by
    funext j
    cases v : R j
    · simp [col,v]
    · simp [col,v,fixed_graph g h d v i.property]
  have changeRight : Score R (palette e G) (col R G) (part f H) F =
      Score R (palette f H) (col R H) (part f H) F := by
    simp only [Score,agree_cols a,z]
  obtain ⟨p,m⟩ := d
  rw [changeRight, score_eq g,score_eq h]
  simp only [fun v => hf.respects e f (m v)]
  exact Equiv.sum_comp p (fun x => F (palette f (lc H x)) (part f (lc H x)))

end LC

/-! ## LMBase -/
namespace LC.LM
variable {V W : Type} [DecidableEq W] {s : W → Bool} {A B : Graph W}
  {C : W → V → Bool} {out : (V → Bool) → Bool}

/-- A triangle inserted on the support of s. -/
structure Insert (s : W → Bool) (A B : Graph W) : Prop where
  g : Simple A
  h : Simple B
  old : ∀ x y, s x = true → s y = true → A x y = false
  add : ∀ x y, B x y = (A x y || (s x && s y && decide (x ≠ y)))

structure Exterior (C : W → V → Bool) (s : W → Bool) (out : (V → Bool) → Bool) : Prop where
  inside : ∀ x, s x = true → out (C x) = false
  shift : ∀ x, s x = true → ∀ c, out (addC (C x) c) = out c

omit [DecidableEq W] in
theorem Exterior.ext {x : W} (p : Exterior C s out) (e : out (C x) = true) : s x = false := by
  cases h : s x
  · rfl
  · rw [p.inside x h] at e; contradiction

theorem Insert.ext {x : W} (t : Insert s A B) (ex : s x = false) : B x = A x := by
  funext y; simp [t.add,ex]

theorem Insert.lc_ext {x u : W} (t : Insert s A B) (ex : s x = false) (eu : s u = false) :
    lc B u x = lc A u x := by
  funext y; simp [lc,t.ext ex,t.ext eu]

theorem Insert.missing {x u : W} (t : Insert s A B) (ex : s x = false) (ne : A u x = false) :
    lc B u x = lc A u x := by
  have n : B u x = false := by rw [t.h.symm,t.ext ex,t.g.symm,ne]
  funext y; simp [lc,t.ext ex,ne,n]

variable [Fintype W]
def hits (s : W → Bool) (A : Graph W) (y : W) := wt (fun x => s x && A y x)
def loadOut (out : (V → Bool) → Bool) (C : W → V → Bool) (A : Graph W) :=
  ∑ x, if out (C x) then deg A x else 0

omit [DecidableEq W] in
theorem obs_out (out : (V → Bool) → Bool) : Obs (loadOut (W:=W) out) := by
  rintro c d S T ⟨p,h,t⟩
  have degEq (x : W) : deg S x = deg T (p x) := wt_eq p (t x)
  unfold loadOut
  simp only [h,degEq]
  exact Equiv.sum_comp p (fun x => if out (d x) then deg T x else 0)

theorem diff {f g s n : W → Bool} (x : W)
    (a : ∀ z, (g z).toNat + 2*(n z).toNat =
        (f z).toNat + (s z).toNat + (decide (z = x)).toNat) :
    wt g + 2*wt n = wt f + wt s + 1 := by
  have u := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => a z)
  have h (z : W) : (decide (z = x)).toNat = if z = x then 1 else 0 := by
    by_cases hx : z = x <;> simp [hx]
  simpa only [wt,Finset.sum_add_distrib,← Finset.mul_sum,h,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using u

theorem Insert.internal_pivot (t : Insert s A B) {x y : W}
    (sx : s x = true) (ey : s y = false) (xy : A y x = true) :
    deg (lc B x) y + 2 * hits s A y = deg (lc A x) y + wt s + 1 := by
  have ne : y ≠ x := fun h => by subst x; simp [ey] at sx
  have rev : A x y = true := (t.g.symm x y).trans xy
  have rev' : B x y = true := by rw [t.h.symm,t.ext ey,xy]
  apply diff x
  intro z
  by_cases ze : z = x
  · subst z
    simp [lc,t.ext ey,sx,xy,t.g.diag,t.h.diag]
  cases sz : s z
  · simp [lc,t.ext ey,rev,rev',t.add,sz,ze]
  have yn : y ≠ z := fun h => by subst z; simp [ey] at sz
  have xz : B x z = true := by simp [t.add,sx,sz,Ne.symm ze]
  simp [lc,t.ext ey,rev,rev',sz,ze,yn,xz,t.old x z sx sz]
  cases A y z <;> rfl

theorem Insert.external_pivot (t : Insert s A B) {x y : W}
    (sx : s x = true) (ey : s y = false) (xy : A y x = true) :
    deg (lc B y) x + 2 * hits s A y = deg (lc A y) x + wt s + 1 := by
  apply diff x
  intro z
  by_cases ze : z = x
  · subst z
    simp [lc,t.ext ey,sx,xy,t.g.diag,t.h.diag]
  cases sz : s z
  · simp [lc,t.ext ey,t.add,sz,ze,ey]
  have xz : B x z = true := by simp [t.add,sx,sz,Ne.symm ze]
  simp [lc,t.ext ey,sx,xy,sz,ze,Ne.symm ze,xz,t.old x z sx sz]
  cases A y z <;> rfl

theorem Insert.fixed_pivot (t : Insert s A B) {x : W}
    (sx : s x = true) (p : W → Bool) (px : p x = true) :
    deg (flip B p) x + 2 * wt (fun y => s y && p y) = deg (flip A p) x + wt s + 1 := by
  apply diff x
  intro z
  by_cases ze : z = x
  · subst z
    simp [flip,sx,px,t.g.diag,t.h.diag]
  cases sz : s z
  · simp [flip,t.add,sz,ze]
  have xz : B x z = true := by simp [t.add,sx,sz,Ne.symm ze]
  simp [flip,px,sz,ze,Ne.symm ze,xz,t.old x z sx sz]
  cases p z <;> rfl

def Line (C : W → V → Bool) (s : W → Bool) :=
  ∀ i x, s x = true → C x i = true → wt (fun y => s y && C y i) = 2

theorem fixed_out (t : Insert s A B) (e : Exterior C s out) (l : Line C s) (m : wt s = 3)
    (i : V) (z : V → Bool) :
    loadOut out (actColor C z i) (flip A (fun x => C x i)) =
    loadOut out (actColor C z i) (flip B (fun x => C x i)) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases sx : s x = true
  · cases px : C x i
    · simp [actColor,px,e.inside x sx]
    have h := t.fixed_pivot sx (fun y => C y i) px
    rw [m,l _ x sx px] at h
    have j : deg (flip A (fun y => C y i)) x = deg (flip B (fun y => C y i)) x := by omega
    rw [j]
  have h : B x = A x := t.ext (by simpa using sx)
  have j : flip B (fun y => C y i) x = flip A (fun y => C y i) x := by funext y; simp [flip,h]
  simp [deg,j]

end LC.LM

/-! ## LMFlow -/
namespace LC.LM
variable {V W : Type} [DecidableEq W] [Fintype W] {s : W → Bool} {A B : Graph W}
  {C : W → V → Bool} {out : (V → Bool) → Bool}

def charge (A : Graph W) (s : W → Bool) (C : W → V → Bool) (out : (V → Bool) → Bool)
    (f : W → ℕ) (i y : W) :=
  if s i && out (C y) && A y i then f y else 0
def debit (s : W → Bool) (A : Graph W) (y : W) := 2 * hits s A y
def value (A : Graph W) (C : W → V → Bool) (out : (V → Bool) → Bool) (u x : W) :=
  if out (pivotColors C A u x) then deg (lc A u) x else 0

theorem pair_change (t : Insert s A B) (e : Exterior C s out) (m : wt s = 3) (u x : W) :
    value B C out u x + charge A s C out (debit s A) u x + charge A s C out (debit s A) x u =
    value A C out u x + charge A s C out (fun _ => 4) u x + charge A s C out (fun _ => 4) x u := by
  have rev (a b : V → Bool) : addC a b = addC b a := by funext j; exact Bool.xor_comm _ _
  cases su : s u <;> cases sx : s x
  · simp [value,deg,t.lc_ext sx su,charge,su,sx,pivotColors,t.ext su,Bool.false_and]
  · have he : out (pivotColors C A u x) =
        if A u x then out (C u) else false := by
      cases b : A u x <;> simp [pivotColors,b,e.inside x sx,rev (C u) (C x),e.shift x sx]
    have pe : pivotColors C B u x = pivotColors C A u x := by simp [pivotColors,t.ext su]
    cases b : A u x
    · simp [value,pe,he,b,charge,su,sx]
    cases j : out (C u)
    · simp [value,pe,he,j,b,charge,su,sx]
    simpa [value,pe,he,j,b,charge,su,sx,debit,m] using t.external_pivot sx su b
  · have ha : out (pivotColors C A u x) = out (C x) := by
      unfold pivotColors; split
      · exact e.shift u su _
      · rfl
    have hb : out (pivotColors C B u x) = out (C x) := by
      unfold pivotColors; split
      · exact e.shift u su _
      · rfl
    cases j : out (C x)
    · simp [value,ha,hb,j,charge,su,sx]
    cases b : A x u
    · have q := t.missing sx ((t.g.symm u x).trans b)
      simp [value,ha,hb,j,charge,su,sx,b,deg,q]
    simpa [value,ha,hb,j,b,charge,su,sx,debit,m] using t.internal_pivot su sx b
  · have h (T : Graph W) : out (pivotColors C T u x) = false := by
      unfold pivotColors; split
      · rw [e.shift u su,e.inside x sx]
      · exact e.inside x sx
    simp [value,h,charge,e.inside u su,e.inside x sx]

omit [DecidableEq W] in
theorem charge_sum (A : Graph W) (s : W → Bool) (C : W → V → Bool)
    (out : (V → Bool) → Bool) (f : W → ℕ) :
    (∑ y, ∑ i, charge A s C out f i y) =
      ∑ y, if out (C y) then hits s A y * f y else 0 := by
  apply Finset.sum_congr rfl
  intro y _
  cases b : out (C y)
  · simp [charge,b]
  have e (i : W) : charge A s C out f i y =
      (s i && A y i).toNat * f y := by
    simp only [charge,b,Bool.and_true]
    cases s i && A y i <;> simp
  simp only [b,if_true,e,hits,wt,Finset.sum_mul]

theorem out_ordinary (t : Insert s A B) (e : Exterior C s out) (m : wt s = 3)
    (eq : (∑ u, loadOut out (pivotColors C A u) (lc A u)) =
          (∑ u, loadOut out (pivotColors C B u) (lc B u))) :
    (∑ y, if out (C y) then hits s A y * hits s A y else 0) =
    (∑ y, if out (C y) then 2 * hits s A y else 0) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => pair_change t e m u x))
  have comm (f : W → ℕ) :
      (∑ u, ∑ x, charge A s C out f u x) = ∑ x, ∑ u, charge A s C out f u x :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at h
  rw [comm (debit s A),comm (fun _ => 4)] at h
  simp only [charge_sum] at h
  have q : (∑ u, ∑ x, value A C out u x) = ∑ u, ∑ x, value B C out u x := eq
  have hh : (∑ y, if out (C y) then hits s A y * debit s A y else 0) =
      ∑ y, if out (C y) then hits s A y * 4 else 0 := by omega
  have l1 (y : W) : (if out (C y) then hits s A y * debit s A y else 0) =
      2 * (if out (C y) then hits s A y * hits s A y else 0) := by
    unfold debit
    split <;> ring
  have l2 (y : W) : (if out (C y) then hits s A y * 4 else 0) =
      2 * (if out (C y) then 2 * hits s A y else 0) := by
    split <;> ring
  simp only [l1,l2,←Finset.mul_sum] at hh
  omega

theorem outside_eq [Fintype V] {R : V → Bool} {z : V → V → Bool}
    (t : Insert s A B) (e : Exterior C s out) (m : wt s = 3) (l : Line C s)
    (h : ∀ F, Obs F → Score R C z A F = Score R C z B F) :
    (∑ y, if out (C y) then hits s A y * hits s A y else 0) =
    (∑ y, if out (C y) then 2 * hits s A y else 0) := by
  have p := h _ (obs_out out)
  simp only [Score,fixed_out t e l m] at p
  exact out_ordinary t e m (Nat.add_left_cancel p)

omit [DecidableEq W] in
theorem no_full (m : wt s = 3) (n : Fintype.card W ≤ 5) (e : Exterior C s out)
    (eq : (∑ y, if out (C y) then hits s A y * hits s A y else 0) =
    (∑ y, if out (C y) then 2 * hits s A y else 0)) (x : W) (ex : out (C x) = true) :
    hits s A x < 3 := by
  classical
  by_contra bad
  have pt (y : W) :
      (if out (C y) then 2 * hits s A y else 0) + (s y).toNat + (if y = x then 4 else 0) ≤
      (if out (C y) then hits s A y * hits s A y else 0) + 1 := by
    cases b : out (C y)
    · have ne : y ≠ x := by intro h; subst y; simp [ex] at b
      cases s y <;> simp [ne]
    rw [e.ext b]
    by_cases j : y = x
    · subst y
      have hi := Nat.mul_le_mul_right (hits s A x) (show 3 ≤ hits s A x by omega)
      simp; omega
    simp [j]
    have sq : ∀ a : ℕ, 2*a ≤ a*a+1 := by
      intro a
      by_cases h : 2 ≤ a
      · have z := Nat.mul_le_mul_right a h; omega
      have h' : a = 0 ∨ a = 1 := by omega
      rcases h' with rfl|rfl <;> simp
    exact sq _
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => pt y)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq', Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Nat.mul_one,eq] at r
  unfold wt at m
  omega

theorem full_impossible [Fintype V] {R : V → Bool} {z : V → V → Bool}
    (t : Insert s A B) (e : Exterior C s out) (m : wt s = 3) (l : Line C s)
    (h : ∀ F, Obs F → Score R C z A F = Score R C z B F)
    (n : Fintype.card W ≤ 5) (x : W) (ex : out (C x) = true) :
    hits s A x < 3 := no_full m n e (outside_eq t e m l h) x ex

end LC.LM

/-! ## PMCount -/
namespace LC.Pure
variable {W : Type} [Fintype W] [DecidableEq W] {T A B : Graph W}

def both (p q : W → Bool) := fun x => p x && q x
def clique (p : W → Bool) : Graph W :=
  fun x y => decide (x ≠ y) && p x && p y
def inside (T : Graph W) (p : W → Bool) := ∑ x, ∑ y, (T x y && p x && p y).toNat
def fall (n : ℕ) := n * (n-1)
def forks (T : Graph W) := ∑ x, fall (deg T x)
def cycles (T : Graph W) := ∑ x, inside T (T x)

omit [DecidableEq W] in
theorem split_wt (p q : W → Bool) :
    wt (fun i => p i ^^ q i) + 2 * wt (both p q) = wt p + wt q := by
  simp only [wt,both,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> cases q i <;> rfl

omit [Fintype W] in
theorem clique_simple (s : W → Bool) : Simple (clique s) := by
  constructor
  · intro x; simp [clique]
  intro x y
  by_cases e : x = y
  · rw [e]
  simp [clique,e,Ne.symm e,Bool.and_comm]

theorem clique_deg (p : W → Bool) (x : W) :
    deg (clique p) x = (p x).toNat * (wt p - 1) := by
  cases h : p x
  · simp [deg,wt,clique,h]
  have q : deg (clique p) x + 1 = wt p := by
    have one : (∑ y, if x = y then 1 else 0 : ℕ) = 1 := by simp
    rw [←one,deg,wt,wt,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases e : x = y
    · subst y; simp [clique,h]
    simp [clique,e,h]
  simp; omega

theorem clique_mass (p : W → Bool) : mass (clique p) = fall (wt p) := by
  simp only [mass,clique_deg,←Finset.sum_mul,fall]
  rfl

theorem inside_clique (s p : W → Bool) :
    inside (clique s) p = fall (wt (both s p)) := by
  rw [←clique_mass]
  unfold inside mass deg wt
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [clique,both,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem flip_count (g : Simple T) (p : W → Bool) :
    mass (flip T p) + 2 * inside T p = mass T + fall (wt p) := by
  have t (x y) : (T x y && clique p x y) = (T x y && p x && p y) := by
    by_cases e : x = y
    · subst y; simp [g.diag]
    simp [clique,e,Bool.and_assoc]
  rw [←clique_mass]
  unfold mass inside
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [deg,both,wt,t,Finset.mul_sum] using split_wt (T x) (clique p x)

theorem ordinary_count (g : Simple T) :
    ordinary T + 2 * cycles T = Fintype.card W * mass T + forks T := by
  have t (x : W) : mass (lc T x) + 2 * inside T (T x) = mass T + fall (deg T x) :=
    flip_count g _
  simpa only [ordinary,cycles,forks,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    using Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => t x)

def tri (A B C : Graph W) := ∑ x, ∑ y, ∑ z, (A x y && B y z && C z x).toNat

omit [DecidableEq W] in
theorem tri_rotate (A B C : Graph W) : tri A B C = tri B C A := by
  unfold tri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  simp only [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

omit [DecidableEq W] in
theorem tri_same (g : Simple T) (M : Graph W) : tri M T T = ∑ x, inside M (T x) := by
  rw [tri_rotate,tri_rotate]
  unfold tri inside
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  rw [g.symm z x]
  simp only [Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]

end LC.Pure

/-! ## PMTriangle -/
namespace LC.Pure
variable {W : Type} [Fintype W] [DecidableEq W]
variable {A B : Graph W} {s : W → Bool}
structure Fill (A B : Graph W) (s : W → Bool) : Prop where
  old : Simple A
  new : Simple B
  size : wt s = 3
  ind : ∀ x y, s x = true → s y = true → A x y = false
  change : ∀ x y, B x y = (A x y || (s x && s y && decide (x ≠ y)))

def hit (s : W → Bool) (T : Graph W) (x : W) := wt (both s (T x))

theorem bit_mul (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

namespace Fill
variable (h : Fill A B s)
include h

theorem edge (x y : W) : (B x y).toNat = (A x y).toNat + (clique s x y).toNat := by
  rw [h.change]
  by_cases e : x = y
  · subst y; simp [clique]
  cases l : s x <;> cases m : s y <;> simp [clique,e,l,m]
  rw [h.ind _ _ l m]

theorem degree (x : W) : deg B x = deg A x + (s x).toNat * 2 := by
  have q : deg B x = deg A x + deg (clique s) x := by
    simp only [deg,wt,h.edge,Finset.sum_add_distrib]
  rw [q,clique_deg,h.size]

theorem volume : mass B = mass A + 6 := by
  have q : mass B = mass A + wt s * 2 := by simp only [mass, h.degree,
    Finset.sum_add_distrib, ←Finset.sum_mul,wt]
  rw [q,h.size]

theorem old_hit (x : W) (hx : s x = true) : hit s A x = 0 := by
  have l (y) : both s (A x) y = false := by
    unfold both; cases t : s y
    · rfl
    rw [h.ind _ _ hx t]; rfl
  simp [hit,wt,l]

theorem new_hit (x : W) (hx : s x = true) : hit s B x = 2 := by
  have l : both s (B x) = clique s x := by
    funext y
    simp only [both,clique,h.change,hx,Bool.true_and,Bool.and_true]
    cases t : s y
    · simp
    rw [h.ind _ _ hx t]; simp
  unfold hit
  rw [l]
  change deg _ _ = _
  rw [clique_deg,h.size,hx]; rfl

theorem off (x : W) (hx : s x = false) : B x = A x := by
  funext y; simp [h.change,hx]

theorem fork_count :
    forks B = forks A + 4 * (∑ x, hit s A x) + 6 := by
  have q (x : W) : fall (deg B x) = fall (deg A x) +
      4 * ((s x).toNat * deg A x) + 2 * (s x).toNat := by
    rw [h.degree]
    cases s x with
    | false => simp
    | true =>
      simp only [Bool.toNat_true, Nat.one_mul, Nat.mul_one, fall]
      cases deg A x with
      | zero => rfl
      | succ d =>
        rw [show d.succ + 2 - 1 = d + 2 by omega,show d.succ - 1 = d by omega]
        ring
  have t : (∑ x, (s x).toNat * deg A x) = ∑ x, hit s A x := by
    simp only [deg,hit,wt,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [h.old.symm y x]
    simp [both,bit_mul]
  unfold forks
  simp only [q,Finset.sum_add_distrib,←Finset.mul_sum,t]
  rw [show (∑ i, (s i).toNat) = 3 from h.size]; rfl

theorem tri_split (C D : Graph W) : tri B C D = tri A C D + tri (clique s) C D := by
  simp only [tri, bit_mul,h.edge,add_mul,Finset.sum_add_distrib]

theorem tri_mixed : tri (clique s) B A = tri (clique s) A A := by
  unfold tri
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  cases e : s z
  · rw [h.new.symm y z,h.off z e,h.old.symm]
  cases t : s x
  · simp [clique,t]
  simp [h.ind z x e t]

theorem tri_last :
    tri (clique s) B B = tri (clique s) A A + 6 := by
  have q (x : W) : inside (clique s) (B x) =
      inside (clique s) (A x) + 2 * (s x).toNat := by
    cases t : s x
    · simp [h.off _ t]
    simp only [inside_clique]
    rw [show wt (both s (A x)) = 0 from h.old_hit _ t,
        show wt (both s (B x)) = 2 from h.new_hit _ t]
    rfl
  rw [tri_same h.new,tri_same h.old]
  simp only [q, Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show (∑ i, (s i).toNat) = 3 from h.size]; rfl

theorem cycle_count : cycles B = cycles A + 3 * (∑ x, fall (hit s A x)) + 6 := by
  have t : tri (clique s) A A = (∑ x, fall (hit s A x)) := by
    rw [tri_same h.old]; simp only [inside_clique,hit]
  have e : tri B B B = tri A A A + 3 * (∑ x, fall (hit s A x)) + 6 := by
    rw [h.tri_split B B,tri_rotate A B B,h.tri_split B A,tri_rotate A B A,
      h.tri_split A A,h.tri_last,h.tri_mixed,t]
    omega
  exact (tri_same h.new B).symm.trans (e.trans (by rw [tri_same h.old];rfl))

theorem formula_five : ordinary B + 6 * (∑ x, fall (hit s A x)) + 6 =
    ordinary A + 6 * Fintype.card W + 4 * ∑ x, hit s A x := by
  have a := ordinary_count h.old
  have b := ordinary_count h.new
  rw [h.volume,h.fork_count,h.cycle_count,Nat.mul_add (Fintype.card W)] at b
  omega

end Fill
end LC.Pure

/-! ## PMForce -/
namespace LC.Pure
variable {W V : Type} [Fintype W] [DecidableEq W] {A B : Graph W} {s : W → Bool}

theorem score_mass [Fintype V] {R : V → Bool} {C z}
    (d : ∀ F, Obs F → Score R C z A F = Score R C z B F) :
    (∑ i : Named R, mass (flip A (fun x => C x i))) + ordinary A =
    (∑ i : Named R, mass (flip B (fun x => C x i))) + ordinary B := by
  apply d (fun _ => mass)
  rintro a b X Y ⟨p,_,e⟩
  have q (x : W) : deg X x = deg Y (p x) := wt_eq p (e x)
  unfold mass
  simp only [q]
  exact Equiv.sum_comp p (deg Y)

namespace Fill
variable (h : Fill A B s)
include h

theorem inside_change (p : W → Bool) :
    inside B p = inside A p + fall (wt (both s p)) := by
  rw [←inside_clique]
  simp only [inside,bit_mul,h.edge,add_mul,Finset.sum_add_distrib]

theorem marked_gain (p : W → Bool) (l : wt (both s p) ≤ 2) :
    mass (flip A p) + 2 ≤ mass (flip B p) := by
  have f := flip_count h.old p
  have g := flip_count h.new p
  rw [h.volume,h.inside_change] at g
  have b : fall (wt (both s p)) ≤ 2 := by
    exact (Nat.mul_le_mul l (show wt (both s p) - 1 ≤ 1 by omega)).trans (by rfl)
  omega

theorem small_gain (m : ∀ x, hit s A x ≤ 2) : ordinary A + 6 ≤ ordinary B := by
  have t (x : W) :
      6 * fall (hit s A x) + 4 * (s x).toNat ≤ 4 * hit s A x + 4 := by
    cases e : s x
    · have l := m x
      have b : fall (hit s A x) ≤ hit s A x := by
        simpa using Nat.mul_le_mul_left (hit s A x) (show hit s A x - 1 ≤ 1 by omega)
      simp only [Bool.toNat_false]
      omega
    rw [h.old_hit x e]; rfl
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => t x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Nat.nsmul_eq_mul, show (∑ x, (s x).toNat) = 3 from h.size] at a
  have q := h.formula_five
  omega

theorem force_three [Fintype V] {R : V → Bool} {C z}
    (d : ∀ F, Obs F → Score R C z A F = Score R C z B F)
    (line : ∀ i : Named R, wt (both s (fun x => C x i)) ≤ 2) :
    ∃ x, s x = false ∧ hit s A x = 3 := by
  by_contra bad
  have m (x : W) : hit s A x ≤ 2 := by
    have a : hit s A x ≤ wt s := by
      apply Finset.sum_le_sum
      intro y _
      simp [both,bit_mul]
      cases s y <;> cases A x y <;> simp
    rw [h.size] at a
    cases t : s x
    · exact Nat.le_of_lt_succ (lt_of_le_of_ne a (fun e => bad ⟨x,t,e⟩))
    simp [h.old_hit _ t]
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Nat.le_of_add_right_le (h.marked_gain _ (line i)))
  have p := score_mass d
  have u := h.small_gain m
  omega

end Fill
end LC.Pure

/-! ## LMCircuit -/
namespace LC.LM
open LC.Pure
variable {V W : Type} {s : W → Bool} {A B : Graph W} {C : W → V → Bool} {x y z : W}

def nullC : V → Bool := fun _ => false

theorem add_comm (a b : V → Bool) : addC a b = addC b a := by
  funext i; exact Bool.xor_comm _ _

theorem add_invol (a b : V → Bool) : addC a (addC a b) = b := by
  funext i; simp [addC,Bool.xor_assoc]

theorem add_self (a : V → Bool) : addC a a = nullC := by
  funext i; simp [addC,nullC]

theorem add_null (a : V → Bool) : addC a nullC = a := by
  funext i; simp [addC,nullC]

structure Circuit (C : W → V → Bool) (s : W → Bool) (x y z : W) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  support : ∀ i, s i = true ↔ i = x ∨ i = y ∨ i = z
  sum : addC (C x) (C y) = C z

def Span3 (a b c u : V → Bool) := u = nullC ∨ u = a ∨ u = b ∨ u = c

noncomputable def outside (a b c : V → Bool) : (V → Bool) → Bool := by
  classical
  exact fun t => decide (¬Span3 a b c t)

theorem outside_iff (a b c t : V → Bool) :
    outside a b c t = true ↔ ¬Span3 a b c t := by
  classical
  simp [outside]

theorem shift_span {a b c : V → Bool} (l : addC a b = c)
    {v t : V → Bool} (h : v = a ∨ v = b ∨ v = c) (u : Span3 a b c t) :
    Span3 a b c (addC v t) := by
  have ab : addC b a = c := (add_comm _ _).trans l
  have ac : addC a c = b := by rw [←l,add_invol]
  have ca : addC c a = b := (add_comm _ _).trans ac
  have bc : addC b c = a := by rw [←ab,add_invol]
  have cb : addC c b = a := (add_comm _ _).trans bc
  rcases h with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl|rfl <;>
    simp only [Span3,add_null,add_self,l,ab,ac,ca,bc,cb] <;> tauto

theorem Circuit.exterior (c : Circuit C s x y z) :
    Exterior C s (outside (C x) (C y) (C z)) := by
  constructor
  · intro i si
    apply Bool.eq_false_iff.mpr
    intro h
    rw [outside_iff] at h
    rcases (c.support i).mp si with rfl|rfl|rfl <;> exact h (by simp [Span3])
  intro i si d
  have cp : C i = C x ∨ C i = C y ∨ C i = C z :=
    ((c.support i).mp si).imp (congrArg C) (Or.imp (congrArg C) (congrArg C))
  apply Bool.eq_iff_iff.mpr
  rw [outside_iff,outside_iff]
  apply not_congr
  refine ⟨fun h => ?_,shift_span c.sum cp⟩
  have h' := shift_span c.sum cp h
  rwa [add_invol] at h'

variable [Fintype W]

theorem Circuit.weight (c : Circuit C s x y z) (p : W → Bool) :
    wt (both s p) = (p x).toNat + (p y).toNat + (p z).toNat := by
  classical
  have ids (w : W) : (both s p w).toNat =
      (if w = x then (p x).toNat else 0) + (if w = y then (p y).toNat else 0) +
      (if w = z then (p z).toNat else 0) := by
    by_cases sw : s w = true
    · rcases (c.support w).mp sw with hx|hy|hz
      · subst w; simp [both,sw,c.xy,c.xz]
      · subst w; simp [both,sw,c.xy.symm,c.yz]
      · subst w; simp [both,sw,c.xz.symm,c.yz.symm]
    have k := mt (c.support w).mpr sw
    simp only [not_or] at k
    simp [both,sw,k.1,k.2.1,k.2.2]
  simp [wt,ids,Finset.sum_add_distrib]

theorem Circuit.marked (c : Circuit C s x y z) (i : V) :
    wt (both s (fun w => C w i)) = 0 ∨ wt (both s (fun w => C w i)) = 2 := by
  rw [c.weight,←c.sum]
  unfold addC
  cases C x i <;> cases C y i <;> simp

theorem Circuit.line (c : Circuit C s x y z) : Line C s := by
  intro i w sw hi
  rcases c.marked i with f|q
  · have e := c.weight (fun v => C v i)
    rw [f] at e
    rcases (c.support w).mp sw with hx|hy|hz <;> subst w <;> rw [hi] at e <;> simp only [Bool.toNat_true] at e <;> omega
  exact q

theorem Circuit.out_of_full (c : Circuit C s x y z)
    (nz : ∀ u, C u ≠ nullC)
    (proper : ∀ u v, C u = C v → A u v = false)
    (u : W) (hit3 : hit s A u = 3) :
    outside (C x) (C y) (C z) (C u) = true := by
  rw [outside_iff]
  unfold hit at hit3
  rw [c.weight] at hit3
  have bd (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp
  have bx := bd (A u x)
  have by' := bd (A u y)
  have bz := bd (A u z)
  rintro (n|e|e|e)
  · exact nz u n
  · rw [proper _ _ e] at hit3; simp only [Bool.toNat_false] at hit3; omega
  · rw [proper _ _ e] at hit3; simp only [Bool.toNat_false] at hit3; omega
  · rw [proper _ _ e] at hit3; simp only [Bool.toNat_false] at hit3; omega

theorem triangle_impossible [DecidableEq W] [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (m : Fintype.card W ≤ 5) (h : Fill A B s) (c : Circuit C s x y z)
    (nz : ∀ u, C u ≠ nullC)
    (proper : ∀ u v, C u = C v → A u v = false)
    (d : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : False := by
  have l (i : Named R) : wt (both s (fun w => C w i)) ≤ 2 := by
    rcases c.marked i with q|q <;> rw [q]
    omega
  obtain ⟨u,_,hu⟩ := h.force_three d l
  have t : Insert s A B := ⟨h.old,h.new,h.ind,h.change⟩
  exact (Nat.ne_of_lt (full_impossible t c.exterior h.size c.line d m u
    (c.out_of_full nz proper u hu))) hu

end LC.LM

/-! ## LMFive -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}

structure Five {W : Type} (a b c d e : W) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e
  de : d ≠ e
  all : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e

theorem Five.rot (h : Five a b c d e) : Five a d e b c :=
  ⟨h.ad,h.ae,h.ab,h.ac,h.de,h.bd.symm,h.cd.symm,h.be.symm,h.ce.symm,h.bc,fun x => by
    have := h.all x; tauto⟩

theorem Five.sum [Fintype W] (h : Five a b c d e) (f : W → ℕ) :
    (∑ x, f x) = f a + f b + f c + f d + f e := by
  classical
  have all : (Finset.univ : Finset W) = {a,b,c,d,e} := by
    ext x
    simp [h.all x]
  rw [all]
  simp [h.ab,h.ac,h.ad,h.ae,h.bc,h.bd,h.be,h.cd,h.ce,h.de]
  omega

theorem Five.small [Fintype W] (h : Five a b c d e) : Fintype.card W ≤ 5 := by
  have t := h.sum (fun _ => 1)
  simp at t
  omega

def support3 [DecidableEq W] (a b c : W) := fun x => decide (x = a ∨ x = b ∨ x = c)

structure Two (C : W → V → Bool) (a b c d e : W) : Prop extends Five a b c d e where
  left : addC (C b) (C c) = C a
  right : addC (C d) (C e) = C a
  inj : Function.Injective C
  nz : ∀ i, C i ≠ nullC

theorem Two.rot (h : Two C a b c d e) : Two C a d e b c :=
  ⟨h.toFive.rot,h.right,h.left,h.inj,h.nz⟩

theorem Two.ab_sum (h : Two C a b c d e) : addC (C a) (C b) = C c := by
  rw [add_comm,←h.left,add_invol]

theorem Two.ac_sum (h : Two C a b c d e) : addC (C a) (C c) = C b := by
  rw [←h.left,add_comm (C b),add_comm _ (C c),add_invol]

theorem Two.exterior_sum (h : Two C a b c d e) :
    addC (C b) (C d) = addC (C c) (C e) := by
  rw [←h.ab_sum,←h.rot.ab_sum]
  funext i
  simp [addC,Bool.xor_assoc,Bool.xor_left_comm]

theorem Two.exterior_sum' (h : Two C a b c d e) :
    addC (C b) (C e) = addC (C c) (C d) := by
  rw [←h.ab_sum,←h.rot.ac_sum]
  funext i
  simp [addC,Bool.xor_assoc,Bool.xor_left_comm]

theorem Two.circuit [DecidableEq W] (h : Two C a b c d e) :
    Circuit C (support3 a b c) a b c :=
  ⟨h.ab,h.ac,h.bc,by simp [support3],h.ab_sum⟩

theorem Two.avoid (h : Two C a b c d e) (x y : W) (hy : y = d ∨ y = e) :
    C x ≠ addC (C b) (C y) := by
  have rev (r : C x = addC (C b) (C y)) : addC (C b) (C x) = C y := by
    rw [r,add_invol]
  intro bad
  have t := rev bad
  rcases h.all x with rfl|rfl|rfl|rfl|rfl
  · rw [add_comm,h.ab_sum] at t
    rcases hy with rfl|rfl
    · exact h.cd (h.inj t)
    exact h.ce (h.inj t)
  · rw [add_self] at t; exact h.nz _ t.symm
  · rw [h.left] at t
    rcases hy with rfl|rfl
    · exact h.ad (h.inj t)
    exact h.ae (h.inj t)
  · have q : addC (C x) (C y) = C b := by
      rw [←t,add_comm (C b),add_invol]
    rcases hy with rfl|rfl
    · rw [add_self] at q; exact h.nz _ q.symm
    rw [h.right] at q; exact h.ab (h.inj q)
  have q : addC (C x) (C y) = C b := by
    rw [←t,add_comm (C b),add_invol]
  rcases hy with rfl|rfl
  · rw [add_comm,h.right] at q; exact h.ab (h.inj q)
  rw [add_self] at q; exact h.nz _ q.symm

theorem Two.sep (h : Two C a b c d e) :
    addC (C b) (C d) ≠ addC (C b) (C e) := by
  intro t
  apply h.de
  apply h.inj
  simpa only [add_invol] using congrArg (addC (C b)) t

variable [Fintype W] [DecidableEq W] {A B : Graph W}

theorem Two.card_s (h : Two C a b c d e) : wt (support3 a b c) = 3 := by
  rw [wt,h.toFive.sum]
  simp [support3,h.ad.symm,h.bd.symm,h.cd.symm,h.ae.symm,h.be.symm,h.ce.symm]

theorem Two.no_add [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (ind : ∀ x y, support3 a b c x = true → support3 a b c y = true → A x y = false)
    (add : ∀ x y, B x y = (A x y || (support3 a b c x && support3 a b c y && decide (x ≠ y))))
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : False :=
  triangle_impossible h.toFive.small ⟨g,g',h.card_s,ind,add⟩ h.circuit h.nz
    (fun _ y e => (h.inj e).symm ▸ g.diag y) t
end LC.LM

/-! ## LMConstraint -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] {A B : Graph W}

def source (j : (V → Bool) → ℕ) (A : Graph W) (C : W → V → Bool) :=
  ∑ u, ∑ x, j (pivotColors C A u x)

def flow (j : (V → Bool) → ℕ) (A : Graph W) (C : W → V → Bool) (u x : W) :=
  (A u x).toNat * j (addC (C u) (C x))

def lost (j : (V → Bool) → ℕ) (A : Graph W) (C : W → V → Bool) (u x : W) :=
  (A u x).toNat * j (C x)

theorem source_loss (j : (V → Bool) → ℕ) (A : Graph W) (C : W → V → Bool) :
    source j A C + (∑ u, ∑ x, lost j A C u x) =
      (∑ _ : W, ∑ x, j (C x)) + (∑ u, ∑ x, flow j A C u x) := by
  unfold source
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  unfold lost flow pivotColors
  cases A u x <;> simp [Nat.add_comm]

theorem weighted [DecidableEq W] [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) (j : (V → Bool) → ℕ) :
    (∑ u, ∑ x, flow j A C u x) + (∑ u, ∑ x, lost j B C u x) =
    (∑ u, ∑ x, flow j B C u x) + (∑ u, ∑ x, lost j A C u x) := by
  let F := fun (c : W → V → Bool) (_ : Graph W) => ∑ x, j (c x)
  have ob : Obs F := by
    rintro p q S U ⟨f,ff,_⟩
    simp only [F,ff]
    exact Equiv.sum_comp f (fun x => j (q x))
  have s : source j A C = source j B C := Nat.add_left_cancel (t F ob)
  have a := source_loss j A C
  have b := source_loss j B C
  omega

noncomputable def probe (z : V → Bool) : (V → Bool) → ℕ := by
  classical
  exact fun c => if c = z then 1 else 0

theorem probe_same (z : V → Bool) : probe z z = 1 := by
  classical
  simp [probe]

theorem probe_ne {p q : V → Bool} (z : q ≠ p) : probe p q = 0 := by
  classical
  simp [probe,z]

theorem Two.constraint [DecidableEq W] [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    let Δ := fun x y => ((B x y).toNat : ℤ) - (A x y).toNat
    Δ a b = Δ a c ∧ Δ a b = Δ b c ∧ Δ a d = Δ a e ∧ Δ a d = Δ d e ∧
    Δ b d = 0 ∧ Δ b e = 0 ∧ Δ c d = 0 ∧ Δ c e = 0 := by
  have k (j : (V → Bool) → ℕ) := weighted t j
  simp only [h.toFive.sum,flow,lost,g.diag,g'.diag,Bool.toNat_false,Nat.zero_mul,
    Nat.zero_add,Nat.add_zero,
    g.symm b a,g'.symm b a,
    g.symm c a,g'.symm c a,
    g.symm d a,g'.symm d a,
    g.symm e a,g'.symm e a,
    g.symm c b,g'.symm c b,
    g.symm d b,g'.symm d b,
    g.symm e b,g'.symm e b,
    g.symm d c,g'.symm d c,
    g.symm e c,g'.symm e c,
    g.symm e d,g'.symm e d,
    add_comm (C b) (C a),
    add_comm (C c) (C a),
    add_comm (C d) (C a),
    add_comm (C e) (C a),
    add_comm (C c) (C b),
    add_comm (C d) (C b),
    add_comm (C e) (C b),
    add_comm (C d) (C c),
    add_comm (C e) (C c),
    add_comm (C e) (C d),
    h.left,h.right,h.ab_sum,h.ac_sum,h.rot.ab_sum,h.rot.ac_sum,
    ← h.exterior_sum,← h.exterior_sum'] at k
  have h1 (v : W) : C v ≠ addC (C b) (C d) := h.avoid _ _ (.inl rfl)
  have h2 (v : W) : C v ≠ addC (C b) (C e) := h.avoid _ _ (.inr rfl)
  have h3 : addC (C b) (C d) ≠ addC (C b) (C e) := h.sep
  have kp := k (probe (addC (C b) (C d)))
  have kq := k (probe (addC (C b) (C e)))
  simp only [probe_ne (h1 a),probe_ne (h2 a),
    probe_ne (h1 b),probe_ne (h2 b),
    probe_ne (h1 c),probe_ne (h2 c),
    probe_ne (h1 d),probe_ne (h2 d),
    probe_ne (h1 e),probe_ne (h2 e),probe_ne h3,probe_ne h3.symm,
    probe_same,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at kp kq
  have kb := k (probe (C b))
  have kc := k (probe (C c))
  have kd := k (probe (C d))
  have ke := k (probe (C e))
  simp only [probe_ne (h1 b).symm,probe_ne (h2 b).symm,
    probe_ne (h1 c).symm,probe_ne (h2 c).symm,
    probe_ne (h1 d).symm,probe_ne (h2 d).symm,
    probe_ne (h1 e).symm,probe_ne (h2 e).symm,probe_same,
    probe_ne (h.inj.ne h.ab),
    probe_ne (h.inj.ne h.ab.symm),
    probe_ne (h.inj.ne h.ac),
    probe_ne (h.inj.ne h.ac.symm),
    probe_ne (h.inj.ne h.ad),
    probe_ne (h.inj.ne h.ad.symm),
    probe_ne (h.inj.ne h.ae),
    probe_ne (h.inj.ne h.ae.symm),
    probe_ne (h.inj.ne h.bc),
    probe_ne (h.inj.ne h.bc.symm),
    probe_ne (h.inj.ne h.bd),
    probe_ne (h.inj.ne h.bd.symm),
    probe_ne (h.inj.ne h.be),
    probe_ne (h.inj.ne h.be.symm),
    probe_ne (h.inj.ne h.cd),
    probe_ne (h.inj.ne h.cd.symm),
    probe_ne (h.inj.ne h.ce),
    probe_ne (h.inj.ne h.ce.symm),
    probe_ne (h.inj.ne h.de),
    probe_ne (h.inj.ne h.de.symm),
    Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at kb kc kd ke
  have bound (i j : W) (T : Graph W) : (T i j).toNat ≤ 1 := by cases T i j <;> simp
  have l1 := bound b d A
  have l2 := bound b d B
  have l3 := bound b e A
  have l4 := bound b e B
  have l5 := bound c d A
  have l6 := bound c d B
  dsimp only
  omega

end LC.LM

/-! ## LMSwap -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


def Mono3 (A : Graph W) (a b c : W) (v : Bool) :=
  A a b = v ∧ A a c = v ∧ A b c = v

def SameCross (A B : Graph W) (b c d e : W) :=
  A b d = B b d ∧ A b e = B b e ∧ A c d = B c d ∧ A c e = B c e

omit [DecidableEq W] [Fintype W] in
theorem SameCross.symm (h : SameCross A B b c d e) : SameCross B A b c d e :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

noncomputable def tag (C : W → V → Bool) (a b c : W) :=
  outside (C a) (C b) (C c)

omit [DecidableEq W] [Fintype W] in
theorem Two.tag_d (h : Two C a b c d e) :
    tag C a b c (C d) = true := by
  rw [tag,outside_iff]
  simp [Span3,h.inj.eq_iff,h.nz d,h.ad.symm,h.bd.symm,h.cd.symm]

omit [DecidableEq W] [Fintype W] in
theorem Two.tag_e (h : Two C a b c d e) :
    tag C a b c (C e) = true := by
  rw [tag,outside_iff]
  simp [Span3,h.inj.eq_iff,h.nz e,h.ae.symm,h.be.symm,h.ce.symm]

omit [DecidableEq W] [Fintype W] in
theorem Two.tag_a (h : Two C a b c d e) :
    tag C a b c (C a) = false := by
  classical
  exact h.circuit.exterior.inside _ (by simp [support3])

omit [Fintype W] in
theorem Two.pivot_tag (h : Two C a b c d e) (A : Graph W) (u x : W) :
    tag C a b c (pivotColors C A u x) =
    (tag C a b c (C x) ^^ (tag C a b c (C u) && A u x)) := by
  have et : Exterior C (support3 a b c) (tag C a b c) := h.circuit.exterior
  cases ax : A u x
  · simp [pivotColors,ax]
  simp only [pivotColors,ax,if_true,Bool.and_true]
  by_cases su : support3 a b c u = true
  · simp [et.shift u su,et.inside u su]
  by_cases sx : support3 a b c x = true
  · rw [add_comm,et.shift x sx,et.inside x sx]; simp
  have ext (x : W) (j : ¬ support3 a b c x = true) : x = d ∨ x = e := by
    have t := h.all x
    simp only [support3,decide_eq_true_eq] at j
    tauto
  have z : tag C a b c nullC = false := by
    apply Bool.eq_false_iff.mpr
    intro q
    rw [tag,outside_iff] at q
    exact q (.inl rfl)
  rcases ext u su with l|l <;> rcases ext x sx with m|m <;>
    rw [l,m] <;> simp [h.tag_d,h.tag_e,h.tag_a,add_self,z,h.right,add_comm (C e) (C d)]

def exposure (C : W → V → Bool) (out : (V → Bool) → Bool) (A : Graph W) :=
  ∑ u, loadOut out (pivotColors C A u) (lc A u)

def count (u : Bool) := (u.toNat : ℤ)
def st (A : Graph W) (b c d e : W) :=
  count (A b d) + count (A b e) + count (A c d) + count (A c e)
def rows2 (A : Graph W) (b c d e : W) :=
  count (A b d) * count (A b e) + count (A c d) * count (A c e)
def cols2 (A : Graph W) (b c d e : W) :=
  count (A b d) * count (A c d) + count (A b e) * count (A c e)

theorem count_not (x : Bool) : count (!x) = 1 - count x := by cases x <;> rfl
theorem count_and (x y : Bool) : count (x && y) = count x * count y := by
  cases x <;> cases y <;> rfl
theorem count_xor (x y : Bool) : count (x ^^ y) = count x + count y - 2 * count x * count y := by
  cases x <;> cases y <;> rfl
theorem count_mul (x : Bool) : count x ^ 2 = count x := by cases x <;> rfl

theorem expose_expand (C : W → V → Bool) (out : (V → Bool) → Bool) (A : Graph W) :
    (exposure C out A : ℤ) =
    ∑ u, ∑ x, count (out (pivotColors C A u x)) * (∑ y, count (lc A u x y)) := by
  have k (u : Bool) (n : ℕ) : (if u then n else 0 : ℕ) = u.toNat * n := by
    cases u <;> simp
  simp only [exposure,loadOut,k,deg,wt,count,Nat.cast_sum,Nat.cast_mul]

set_option maxHeartbeats 2500000 in
theorem Two.exposure_delta (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (l : Mono3 A a b c true) (r : Mono3 A a d e false)
    (l' : Mono3 B a b c false) (r' : Mono3 B a d e true)
    (y : SameCross A B b c d e) :
    (exposure C (tag C a b c) B : ℤ) - exposure C (tag C a b c) A =
    16 - 2 * st A b c d e - 8 * rows2 A b c d e + 8 * cols2 A b c d e := by
  obtain ⟨lab,lac,lbc⟩ := l
  obtain ⟨rad,rae,rde⟩ := r
  obtain ⟨lab',lac',lbc'⟩ := l'
  obtain ⟨rad',rae',rde'⟩ := r'
  obtain ⟨bd,be,cd,ce⟩ := y
  have et : Exterior C (support3 a b c) (tag C a b c) := h.circuit.exterior
  have tb := et.inside b (by simp [support3])
  have tc := et.inside c (by simp [support3])
  have sumZ (f : W → ℤ) : (∑ x, f x) = f a + f b + f c + f d + f e := by
    have all : (Finset.univ : Finset W) = {a,b,c,d,e} := by
      ext x
      simp [h.all x]
    rw [all]
    simp [h.ab,h.ac,h.ad,h.ae,h.bc,h.bd,h.be,h.cd,h.ce,h.de]
    omega
  simp only [expose_expand,sumZ,lc,h.pivot_tag,g.diag,g'.diag,
    g.symm b a,g'.symm b a,
    g.symm c a,g'.symm c a,
    g.symm d a,g'.symm d a,
    g.symm e a,g'.symm e a,
    g.symm c b,g'.symm c b,
    g.symm d b,g'.symm d b,
    g.symm e b,g'.symm e b,
    g.symm d c,g'.symm d c,
    g.symm e c,g'.symm e c,
    g.symm e d,g'.symm e d,
    lab,lac,lbc,rad,rae,rde,lab',lac',lbc',rad',rae',rde',←bd,←be,←cd,←ce,
    h.tag_a,tb,tc,h.tag_d,h.tag_e,
    h.ab,h.ab.symm,h.ac,h.ac.symm,h.ad,h.ad.symm,h.ae,h.ae.symm,h.bc,h.bc.symm,h.bd,h.bd.symm,h.be,h.be.symm,h.cd,h.cd.symm,h.ce,h.ce.symm,h.de,h.de.symm,
    ne_eq,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
    Bool.false_and,Bool.true_and,Bool.and_true,Bool.and_false,Bool.false_xor,Bool.true_xor,
    Bool.xor_false,Bool.xor_true, Bool.not_false,Bool.not_true]
  simp only [count_and,count_xor,count_not,show count false = 0 by rfl,show count true = 1 by rfl,
    st,rows2,cols2,zero_mul,zero_add,add_zero,one_mul]
  ring_nf
  simp only [count_mul]
  ring
end LC.LM

/-! ## LMSwapEnd -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


omit [DecidableEq W] [Fintype W] in
theorem positive_delta (A : Graph W) (b c d e : W) :
    0 < 16 - 2 * st A b c d e - 8 * rows2 A b c d e + 8 * cols2 A b c d e := by
  have t (u v : Bool) : 2 * (count u * count v) ≤ count u + count v ∧
      0 ≤ count u * count v ∧ count u + count v ≤ 1 + count u * count v := by
    cases u <;> cases v <;> simp [count]
  have i := t (A b d) (A b e)
  have j := t (A c d) (A c e)
  have k := t (A b d) (A c d)
  have l := t (A b e) (A c e)
  unfold st rows2 cols2
  omega

theorem Two.swap_fixed (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (l : Mono3 A a b c true) (r : Mono3 A a d e false)
    (l' : Mono3 B a b c false) (r' : Mono3 B a d e true)
    (y : SameCross A B b c d e) (i : V) (z : V → Bool) :
    loadOut (tag C a b c) (actColor C z i) (flip A (fun x => C x i)) ≤
    loadOut (tag C a b c) (actColor C z i) (flip B (fun x => C x i)) := by
  obtain ⟨lab,lac,lbc⟩ := l
  obtain ⟨rad,rae,rde⟩ := r
  obtain ⟨lab',lac',lbc'⟩ := l'
  obtain ⟨rad',rae',rde'⟩ := r'
  obtain ⟨bd,be,cd,ce⟩ := y
  have et : Exterior C (support3 a b c) (tag C a b c) := h.circuit.exterior
  have tb := et.inside b (by simp [support3])
  have tc := et.inside c (by simp [support3])
  have hold (u v w : V → Bool) (p : u i = true) (e : addC v w = u) :
      (!(v i)).toNat + (!(w i)).toNat = (v i).toNat + (w i).toNat := by
    have s : (v i ^^ w i) = true := (congrFun e i).trans p
    cases b1 : v i <;> cases b2 : w i <;> simp [b1,b2] at s ⊢
  apply Finset.sum_le_sum
  intro x _
  split
  · next hh =>
      rcases h.all x with ex|ex|ex|ex|ex <;> subst x
      · cases p : C a i
        · simp [actColor,p,h.tag_a] at hh
        have u := hold _ _ _ p h.left
        have v := hold _ _ _ p h.right
        simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,h.ab,h.ac,h.ad,h.ae,
          lab,lac,rad,rae,lab',lac',rad',rae']
        omega
      · cases p : C b i
        · simp [actColor,p,tb] at hh
        have u := hold _ _ _ p h.ac_sum
        simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,h.ab.symm,h.bc,
          g.symm b a,g'.symm b a,lab,lbc,lab',lbc',bd,be]
        omega
      · cases p : C c i
        · simp [actColor,p,tc] at hh
        have u := hold _ _ _ p h.ab_sum
        simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,h.ac.symm,h.bc.symm,
          g.symm c a,g'.symm c a,g.symm c b,g'.symm c b,lac,lbc,lac',lbc',cd,ce]
        omega
      · cases p : C d i
        · simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,g.symm d a,g'.symm d a,
            g.symm d b,g'.symm d b,g.symm d c,g'.symm d c,rad,rde,rad',rde',bd,cd]
          omega
        have u := hold _ _ _ p h.rot.ac_sum
        simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,h.ad.symm,h.de,
          g.symm d a,g'.symm d a,g.symm d b,g'.symm d b,g.symm d c,g'.symm d c,rad,rde,rad',rde',bd,cd]
        omega
      · cases p : C e i
        · simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,g.symm e a,g'.symm e a,
            g.symm e b,g'.symm e b,g.symm e c,g'.symm e c,g.symm e d,g'.symm e d,
            rae,rde,rae',rde',be,ce]
          omega
        have u := hold _ _ _ p h.rot.ab_sum
        simp [deg,wt,h.toFive.sum,flip,g.diag,g'.diag,p,h.ae.symm,h.de.symm,
          g.symm e a,g'.symm e a,g.symm e b,g'.symm e b,g.symm e c,g'.symm e c,g.symm e d,g'.symm e d,
          rae,rde,rae',rde',be,ce]
        omega
  exact Nat.le_refl _

theorem Two.no_swap [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (l : Mono3 A a b c true) (r : Mono3 A a d e false)
    (l' : Mono3 B a b c false) (r' : Mono3 B a d e true)
    (y : SameCross A B b c d e)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : False := by
  have eq := t _ (obs_out (tag C a b c))
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i : Named R => fun _ =>
    h.swap_fixed g g' l r l' r' y i (Z i))
  have hp := h.exposure_delta g g' l r l' r' y
  have lt := positive_delta A b c d e
  unfold exposure at hp
  unfold Score at eq
  omega

end LC.LM

/-! ## LMBoth -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


def Isolate (A : Graph W) := ∃ x, ∀ y, A x y = false
noncomputable def emptyTest (_ : W → V → Bool) (A : Graph W) : ℕ := by
  classical
  exact if Isolate A then 1 else 0

omit [Fintype W] [DecidableEq W] in
theorem obs_empty : Obs (emptyTest (W:=W) (V:=V)) := by
  classical
  rintro b c X Y ⟨p,_,m⟩
  have eq : Isolate X ↔ Isolate Y := by
    constructor
    · rintro ⟨x,h⟩
      refine ⟨p x,fun y => ?_⟩
      simpa using (m x (p.symm y)).symm.trans (h _)
    rintro ⟨x,h⟩
    refine ⟨p.symm x,fun y => ?_⟩
    rw [m,p.apply_symm_apply,h]
  simp [emptyTest,eq]

omit [Fintype W] [DecidableEq W] in
theorem Two.none_left (h : Two C a b c d e) (g : Simple A)
    (l : Mono3 A a b c false) (r : Mono3 A a d e false) :
    ∀ y, A a y = false := by
  intro y
  rcases h.all y with j|j|j|j|j <;> rw [j]
  · exact g.diag _
  · exact l.1
  · exact l.2.1
  · exact r.1
  exact r.2.1

omit [Fintype W] [DecidableEq W] in
theorem Two.full_right (h : Two C a b c d e) (g : Simple A)
    (l : Mono3 A a b c true) (r : Mono3 A a d e true) :
    ¬ Isolate A := by
  rintro ⟨x,t⟩
  rcases h.all x with j|j|j|j|j <;> subst x
  · exact Bool.noConfusion ((t b).symm.trans l.1)
  · exact Bool.noConfusion (((t a).symm.trans (g.symm _ _)).trans l.1)
  · exact Bool.noConfusion (((t a).symm.trans (g.symm _ _)).trans l.2.1)
  · exact Bool.noConfusion (((t a).symm.trans (g.symm _ _)).trans r.1)
  exact Bool.noConfusion (((t a).symm.trans (g.symm _ _)).trans r.2.1)

omit [Fintype W] in
theorem pivot_full {T : Graph W} (g : Simple T) (n : ¬Isolate T) (u : W) :
    ¬ Isolate (lc T u) := by
  rintro ⟨x,t⟩
  have f : T u x = false := by
    have z := t u
    simpa [lc,g.diag,g.symm x u] using z
  apply n
  exact ⟨x,fun y => by simpa [lc,f] using t y⟩

omit [Fintype W] in
theorem pair_survives (i : V) {x y u : W} (e : addC (C y) (C u) = C x)
    (xy : A x y = true) (xu : A x u = true) :
    ¬ ∀ w, flip A (fun v => C v i) x w = false := by
  intro bad
  have keep (y : W) (h : A x y = true) : C x i = true ∧ C y i = true := by
    have t := bad y
    simp [flip,h] at t
    exact ⟨t.1.2,t.2⟩
  have k := congrFun e i
  simp only [addC,(keep _ xy).1,(keep _ xy).2,(keep _ xu).2] at k
  contradiction

omit [Fintype W] in
theorem Two.flip_full (h : Two C a b c d e) (g : Simple A)
    (l : Mono3 A a b c true) (r : Mono3 A a d e true) (i : V) :
    ¬ Isolate (flip A (fun v => C v i)) := by
  rintro ⟨x,t⟩
  rcases h.all x with j|j|j|j|j <;> subst x
  · exact pair_survives i h.left l.1 l.2.1 t
  · exact pair_survives i h.ac_sum ((g.symm _ _).trans l.1) l.2.2 t
  · exact pair_survives i h.ab_sum ((g.symm _ _).trans l.2.1) ((g.symm _ _).trans l.2.2) t
  · exact pair_survives i h.rot.ac_sum ((g.symm _ _).trans r.1) r.2.2 t
  exact pair_survives i h.rot.ab_sum ((g.symm _ _).trans r.2.1) ((g.symm _ _).trans r.2.2) t

theorem Two.no_both [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (l : Mono3 A a b c false) (r : Mono3 A a d e false)
    (l' : Mono3 B a b c true) (r' : Mono3 B a d e true)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : False := by
  classical
  have s := t _ obs_empty
  have pos : Score R C Z A emptyTest > 0 := by
    have iso : Isolate (lc A a) := ⟨a,fun y => (keep g _ _).trans (h.none_left g l r y)⟩
    apply Nat.add_pos_right
    apply Finset.sum_pos'
    · exact fun _ _ => Nat.zero_le _
    exact ⟨a,Finset.mem_univ _,by simp [emptyTest,iso]⟩
  rw [s] at pos
  have rwf (i : Named R) := h.flip_full g' l' r' i
  have rwo (u : W) := pivot_full g' (h.full_right g' l' r') u
  simp [Score,emptyTest,rwf,rwo] at pos

end LC.LM

/-! ## LMTwo -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


def SameLine (A B : Graph W) (a b c : W) :=
  A a b = B a b ∧ A a c = B a c ∧ A b c = B b c

omit [Fintype W] [DecidableEq W] in
theorem SameLine.symm (s : SameLine A B a b c) : SameLine B A a b c :=
  ⟨s.1.symm,s.2.1.symm,s.2.2.symm⟩

omit [Fintype W] [DecidableEq W] in
theorem SameCross.rot (g : Simple A) (g' : Simple B) (s : SameCross A B b c d e) :
    SameCross A B d e b c := by
  obtain ⟨bd,be,cd,ce⟩ := s
  unfold SameCross
  rw [g.symm d b,g'.symm d b,g.symm d c,g'.symm d c,g.symm e b,g'.symm e b,g.symm e c,g'.symm e c]
  exact ⟨bd,cd,be,ce⟩

omit [Fintype W] [DecidableEq W] in
theorem SameLine.by_mono {u : Bool} (v : Mono3 A a b c u) (w : Mono3 B a b c u) :
    SameLine A B a b c :=
  ⟨v.1.trans w.1.symm,v.2.1.trans w.2.1.symm,v.2.2.trans w.2.2.symm⟩

omit [Fintype W] [DecidableEq W] in
theorem Edge_class (A B : Graph W) (x y z : W)
    (t1 : ((B x y).toNat : ℤ) - (A x y).toNat = (B x z).toNat - ((A x z).toNat : ℤ))
    (t2 : ((B x y).toNat : ℤ) - (A x y).toNat = (B y z).toNat - ((A y z).toNat : ℤ)) :
    SameLine A B x y z ∨ Mono3 A x y z false ∧ Mono3 B x y z true ∨
      Mono3 A x y z true ∧ Mono3 B x y z false := by
  have eq (a b : Bool) (e : ((b.toNat : ℤ) - a.toNat = 0)) : a = b := by
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> first | rfl | omega
  have pos (a b : Bool) (e : (0 < (b.toNat : ℤ) - a.toNat)) : a = false ∧ b = true := by
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> first | exact ⟨rfl,rfl⟩ | omega
  rcases lt_trichotomy ((B x y).toNat - ((A x y).toNat : ℤ)) 0 with h|h|h
  · have i := pos (B x y) (A x y) (by omega)
    have j := pos (B x z) (A x z) (by omega)
    have k := pos (B y z) (A y z) (by omega)
    exact .inr (.inr ⟨⟨i.2,j.2,k.2⟩,i.1,j.1,k.1⟩)
  · exact .inl ⟨eq _ _ h,eq _ _ (t1.symm.trans h),eq _ _ (t2.symm.trans h)⟩
  have i := pos (A x y) (B x y) h
  have j := pos (A x z) (B x z) (by omega)
  have k := pos (A y z) (B y z) (by omega)
  exact .inr (.inl ⟨⟨i.1,j.1,k.1⟩,i.2,j.2,k.2⟩)

omit [Fintype W] [DecidableEq W] in
theorem Five.unique (n : Five a b c d e)
    (g : Simple A) (g' : Simple B)
    (l : SameLine A B a b c) (r : SameLine A B a d e) (q : SameCross A B b c d e) :
    A = B := by
  obtain ⟨ab,ac,bc⟩ := l
  obtain ⟨ad,ae,de⟩ := r
  obtain ⟨bd,be,cd,ce⟩ := q
  funext x y
  rcases n.all x with xx|xx|xx|xx|xx <;> rw [xx] <;>
    rcases n.all y with yy|yy|yy|yy|yy <;> rw [yy] <;>
    first | rw [g.diag,g'.diag] | assumption | rw [g.symm,g'.symm]; assumption

theorem Two.no_single [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (l : Mono3 A a b c false) (l' : Mono3 B a b c true)
    (r : SameLine A B a d e) (y : SameCross A B b c d e)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : False := by
  obtain ⟨ab,ac,bc⟩ := l
  let s := support3 a b c
  have ind : ∀ x y, s x = true → s y = true → A x y = false := by
    intro x y sx sy
    rcases (h.circuit.support x).mp sx with mx|mx|mx <;> rw [mx] <;>
      rcases (h.circuit.support y).mp sy with my|my|my <;> rw [my] <;>
      first | exact g.diag _ | assumption | rw [g.symm]; assumption
  let D : Graph W := fun x y => A x y || (s x && s y && decide (x ≠ y))
  have dg : Simple D := by
    constructor
    · intro x; simp [D,g.diag]
    intro x y
    by_cases eq : x = y
    · subst y; rfl
    simp [D,g.symm x y,eq,Ne.symm eq,Bool.and_comm]
  have d3 : Mono3 D a b c true := by
    simp [Mono3,D,s,support3,h.ab,h.ac,h.bc]
  have sd : s d = false := by simp [s,support3,h.ad.symm,h.bd.symm,h.cd.symm]
  have se : s e = false := by simp [s,support3,h.ae.symm,h.be.symm,h.ce.symm]
  have dr : SameLine D B a d e := by
    simpa [SameLine,D,sd,se] using r
  have dc : SameCross D B b c d e := by
    simpa [SameCross,D,sd,se] using y
  have he := h.toFive.unique dg g' (SameLine.by_mono d3 l') dr dc
  exact h.no_add g g' ind (fun x y => by rw [←he]) t

theorem Two.complete [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Two C a b c d e) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : A = B := by
  obtain ⟨la,lb,ra,rb,ubd,ube,ucd,uce⟩ := h.constraint g g' t
  have q (x y : Bool) (e : (y.toNat : ℤ) - x.toNat = 0) : x = y := by
    cases x <;> cases y <;> simp at e ⊢
  have cross : SameCross A B b c d e :=
    ⟨q _ _ ubd,q _ _ ube,q _ _ ucd,q _ _ uce⟩
  have rot := SameCross.rot g g' cross
  have t' : ∀ F, Obs F → Score R C Z B F = Score R C Z A F := fun _ f => (t _ f).symm
  rcases Edge_class A B a b c la lb with l|⟨l,l'⟩|⟨l,l'⟩ <;>
    rcases Edge_class A B a d e ra rb with r|⟨r,r'⟩|⟨r,r'⟩
  · exact h.toFive.unique g g' l r cross
  · exact (h.rot.no_single g g' r r' l rot t).elim
  · exact (h.rot.no_single g' g r' r l.symm rot.symm t').elim
  · exact (h.no_single g g' l l' r cross t).elim
  · exact (h.no_both g g' l r l' r' t).elim
  · exact (h.no_swap g' g l' r' l r cross.symm t').elim
  · exact (h.no_single g' g l' l r.symm cross.symm t').elim
  · exact (h.no_swap g g' l r l' r' cross t).elim
  exact (h.no_both g' g l' r' l r t').elim

end LC.LM

/-! ## LMOutside -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


variable {s : W → Bool} {x y u v : W}

theorem Five.from_card (m : Fintype.card W ≤ 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d)
    (ce : c ≠ e) (de : d ≠ e) : Five a b c d e := by
  refine ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,?_⟩
  intro x
  by_contra t
  simp only [not_or] at t
  obtain ⟨xa,xb,xc,xd,xe⟩ := t
  have l := Finset.card_le_univ ({x,a,b,c,d,e} : Finset W)
  simp [xa,xb,xc,xd,xe,ab,ac,ad,ae,bc,bd,be,cd,ce,de] at l
  omega

omit [DecidableEq W] [Fintype W] in
theorem Circuit.notin (q : Circuit C s a b c) (ex : s x = false) :
    a ≠ x ∧ b ≠ x ∧ c ≠ x := by
  have n : ¬(x = a ∨ x = b ∨ x = c) := by rw [←q.support,ex]; simp
  simp only [not_or] at n
  exact ⟨Ne.symm n.1,Ne.symm n.2.1,Ne.symm n.2.2⟩

omit [DecidableEq W] [Fintype W] in
theorem Circuit.rot (q : Circuit C s a b c) : Circuit C s b c a := by
  refine ⟨q.yz,q.xy.symm,q.xz.symm,?_,?_⟩
  · intro w; rw [q.support]; tauto
  rw [←q.sum,add_comm (C a),add_invol]

omit [DecidableEq W] [Fintype W] in
theorem Circuit.pair (q : Circuit C s a b c) (sx : s x = true) (sy : s y = true)
    (xy : x ≠ y) : ∃ z, s z = true ∧ addC (C x) (C y) = C z := by
  have sa := (q.support a).mpr (.inl rfl)
  have sb := (q.support b).mpr (.inr (.inl rfl))
  have sc := (q.support c).mpr (.inr (.inr rfl))
  rcases (q.support x).mp sx with i|i|i <;> subst x <;>
    rcases (q.support y).mp sy with j|j|j <;> subst y
  · contradiction
  · exact ⟨_,sc,q.sum⟩
  · exact ⟨_,sb,(add_comm _ _).trans q.rot.rot.sum⟩
  · exact ⟨_,sc,(add_comm _ _).trans q.sum⟩
  · contradiction
  · exact ⟨_,sa,q.rot.sum⟩
  · exact ⟨_,sb,q.rot.rot.sum⟩
  · exact ⟨_,sa,(add_comm _ _).trans q.rot.sum⟩
  contradiction

structure One (C : W → V → Bool) (s : W → Bool) (a b c : W) : Prop where
  q : Circuit C s a b c
  m : Fintype.card W ≤ 5
  inj : Function.Injective C
  nz : ∀ x, C x ≠ nullC
  unique : ∀ x y u v w, ¬ Two C x y u v w

theorem One.five (h : One C s a b c) (ex : s x = false) (ey : s y = false)
    (xy : x ≠ y) : Five a b c x y :=
  Five.from_card h.m h.q.xy h.q.xz (h.q.notin ex).1 (h.q.notin ey).1
    h.q.yz (h.q.notin ex).2.1 (h.q.notin ey).2.1 (h.q.notin ex).2.2 (h.q.notin ey).2.2 xy

theorem One.no_more (h : One C s a b c) (ex : s x = false) (ey : s y = false)
    (xy : x ≠ y) (sz : s u = true) : addC (C x) (C y) ≠ C u := by
  intro e
  rcases (h.q.support u).mp sz with j|j|j <;> subst u
  · exact h.unique _ _ _ _ _ ⟨h.five ex ey xy,h.q.rot.sum,e,h.inj,h.nz⟩
  · have h' : One C s b c a := ⟨h.q.rot,h.m,h.inj,h.nz,h.unique⟩
    exact h.unique _ _ _ _ _ ⟨h'.five ex ey xy,h'.q.rot.sum,e,h.inj,h.nz⟩
  have h' : One C s c a b := ⟨h.q.rot.rot,h.m,h.inj,h.nz,h.unique⟩
  exact h.unique _ _ _ _ _ ⟨h'.five ex ey xy,h'.q.rot.sum,e,h.inj,h.nz⟩

theorem One.leftover (h : One C s a b c) (ex : s x = false) (ey : s y = false)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) : s u = true := by
  have l := (h.five ex ey xy).all u
  rw [h.q.support]
  tauto

theorem One.fresh (h : One C s a b c) (ex : s x = false) (xy : x ≠ y) :
    addC (C x) (C y) ≠ C u := by
  intro e
  have ey : addC (C x) (C u) = C y := by rw [←e,add_invol]
  have exy : addC (C y) (C u) = C x := by rw [←e,add_comm (C x),add_invol]
  have xu : x ≠ u := by
    intro j; subst u; rw [add_self] at ey; exact h.nz _ ey.symm
  have yu : y ≠ u := by
    intro j; subst u; rw [add_self] at exy; exact h.nz _ exy.symm
  cases sy : s y
  · exact h.no_more ex sy xy (h.leftover ex sy xy xu yu) e
  cases su : s u
  · exact h.no_more ex su xu sy ey
  obtain ⟨w,sw,ew⟩ := h.q.pair sy su yu
  have wx := h.inj (ew.symm.trans exy)
  rw [wx,ex] at sw; contradiction

theorem One.distinct (h : One C s a b c) (ex : s x = false)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    addC (C x) (C y) ≠ addC (C u) (C v) := by
  have avoid (z i j : W) (xz : x ≠ z) (si : s i = true) (sj : s j = true) (ij : i ≠ j) :
      addC (C x) (C z) ≠ addC (C i) (C j) := by
    obtain ⟨w,_,ew⟩ := h.q.pair si sj ij
    rw [ew]
    exact h.fresh ex xz
  intro e
  have eu : addC (C x) (C u) = addC (C y) (C v) := by
    have a := congrArg (addC (C u)) e
    rw [add_invol] at a
    have b := congrArg (addC (C y)) a
    rw [←b]
    funext i; simp [addC,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  have ev : addC (C x) (C v) = addC (C y) (C u) := by
    have a := congrArg (addC (C v)) e
    rw [add_comm (C u),add_invol] at a
    rw [←a]
    funext i; simp [addC,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  cases sy : s y
  · exact avoid y u v xy (h.leftover ex sy xy xu yu) (h.leftover ex sy xy xv yv) uv e
  cases su : s u
  · exact avoid u y v xu sy (h.leftover ex su xu xv uv) yv eu
  exact avoid v y u xv sy su yu ev

theorem One.pairs (h : One C s a b c) (ex : s x = false) (xy : x ≠ y) (uv : u ≠ v)
    (e : addC (C x) (C y) = addC (C u) (C v)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have can {i j k : W} (e : addC (C i) (C j) = addC (C i) (C k)) : j = k :=
    h.inj (by simpa only [add_invol] using congrArg (addC (C i)) e)
  by_cases xu : x = u
  · subst u; exact .inl ⟨rfl,can e⟩
  by_cases xv : x = v
  · subst v; rw [add_comm (C u)] at e; exact .inr ⟨rfl,can e⟩
  by_cases yu : y = u
  · subst u; rw [add_comm (C x)] at e; exact .inr ⟨can e,rfl⟩
  by_cases yv : y = v
  · subst v; rw [add_comm (C x),add_comm (C u)] at e; exact .inl ⟨can e,rfl⟩
  exact (h.distinct ex xy xu xv yu yv uv e).elim

end LC.LM

/-! ## LMOne -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


variable {s : W → Bool} {x y u v : W} [Fintype V] {R : V → Bool} {Z : V → V → Bool}

theorem One.popular (h : One C s a b c) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (ex : s x = false) (xy : A x y = true) : B x y = true := by
  have ne : x ≠ y := by intro w; subst y; simp [g.diag] at xy
  let z := addC (C x) (C y)
  have none (T : Graph W) (u v : W) : lost (probe z) T C u v = 0 := by
    simp [lost,probe_ne (h.fresh (u:=v) ex ne).symm,z]
  have eq := weighted t (probe z)
  simp only [none,Finset.sum_const_zero,Nat.add_zero] at eq
  have pos : 0 < ∑ u, ∑ v, flow (probe z) A C u v := by
    apply Finset.sum_pos'
    · exact fun _ _ => Nat.zero_le _
    refine ⟨x,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => Nat.zero_le _) ?_⟩
    exact ⟨y,Finset.mem_univ _,by simp [flow,z,xy,probe_same]⟩
  rw [eq] at pos
  by_contra bad
  have zero (i j : W) : flow (probe z) B C i j = 0 := by
    cases p : B i j
    · simp [flow,p]
    have ij : i ≠ j := by intro w; subst j; simp [g'.diag] at p
    by_cases e : z = addC (C i) (C j)
    · rcases h.pairs ex ne ij e with ⟨l,m⟩|⟨l,m⟩
      · rw [←l,←m] at p; contradiction
      rw [←l,←m,g'.symm] at p; contradiction
    simp [flow,p,probe_ne (Ne.symm e)]
  simp [zero] at pos

theorem One.other_edges (h : One C s a b c) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (x y : W) (ex : s x = false ∨ s y = false) : A x y = B x y := by
  have ord (u v : W) (eu : s u = false) : A u v = B u v := by
    have t' : ∀ F, Obs F → Score R C Z B F = Score R C Z A F := fun F f => (t F f).symm
    exact Bool.eq_iff_iff.mpr ⟨h.popular g g' t eu,h.popular g' g t' eu⟩
  rcases ex with l|l
  · exact ord _ _ l
  rw [g.symm,g'.symm,ord _ _ l]

def three (s : W → Bool) : Finset W := Finset.univ.filter fun x => s x

omit [DecidableEq W] in
theorem cut_sum (s : W → Bool) (f g : W → ℕ)
    (other : ∀ x, s x = false → f x = g x)
    (eq : ∑ x, f x = ∑ x, g x) :
    ∑ x ∈ three s, f x = ∑ x ∈ three s, g x := by
  have rem : ∑ x ∈ Finset.univ.filter (fun x => ¬ s x = true), f x =
      ∑ x ∈ Finset.univ.filter (fun x => ¬ s x = true), g x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact other x (by simpa using (Finset.mem_filter.mp hx).2)
  have a := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (fun x => s x = true) f
  have b := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (fun x => s x = true) g
  unfold three
  rw [rem,eq] at a
  exact Nat.add_right_cancel (a.trans b.symm)

omit [DecidableEq W] in
theorem cut_square (s : W → Bool) (f g : W → W → ℕ)
    (other : ∀ x y, s x = false ∨ s y = false → f x y = g x y)
    (eq : ∑ x, ∑ y, f x y = ∑ x, ∑ y, g x y) :
    ∑ x ∈ three s, ∑ y ∈ three s, f x y =
    ∑ x ∈ three s, ∑ y ∈ three s, g x y := by
  have a := cut_sum s (fun x => ∑ y, f x y) (fun x => ∑ y, g x y)
    (fun x ex => Finset.sum_congr rfl (fun y _ => other x y (.inl ex))) eq
  rw [Finset.sum_comm,Finset.sum_comm (f:=g)] at a
  rw [Finset.sum_comm,Finset.sum_comm (f:=g)]
  exact cut_sum s (fun y => ∑ x ∈ three s, f x y) (fun y => ∑ x ∈ three s, g x y)
    (fun y ey => Finset.sum_congr rfl (fun x _ => other x y (.inr ey))) a

omit [Fintype V] in
theorem Circuit.sum3 (q : Circuit C s a b c) (f : W → ℕ) :
    ∑ x ∈ three s, f x = f a + f b + f c := by
  have h : three s = {a,b,c} := by
    ext x
    simp [three,q.support]
  rw [h]; simp [q.xy,q.xz,q.yz]; omega

omit [Fintype V] in
theorem Circuit.size (q : Circuit C s a b c) : wt s = 3 := by
  have l := q.sum3 (fun _ => 1)
  have z : wt s = ∑ x ∈ three s, 1 := by
    unfold wt three
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    cases s x <;> simp
  rw [z,l]

theorem One.synchronize (h : One C s a b c) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    SameLine A B a b c ∨ Mono3 A a b c false ∧ Mono3 B a b c true ∨
      Mono3 A a b c true ∧ Mono3 B a b c false := by
  let T := fun (j : (V → Bool) → ℕ) (x y : W) => flow j A C x y + lost j B C x y
  let U := fun (j : (V → Bool) → ℕ) (x y : W) => flow j B C x y + lost j A C x y
  have p (j : (V → Bool) → ℕ) (x y : W) (e : s x = false ∨ s y = false) :
      T j x y = U j x y := by simp [T,U,flow,lost,h.other_edges g g' t x y e]
  have k (j : (V → Bool) → ℕ) := cut_square s (T j) (U j) (p j)
    (by simpa only [T,U,Finset.sum_add_distrib] using weighted t j)
  simp only [h.q.sum3,T,U,flow,lost,g.diag,g'.diag,Bool.toNat_false,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    g.symm b a,g'.symm b a,g.symm c a,g'.symm c a,g.symm c b,g'.symm c b,
    add_comm (C b) (C a),add_comm (C c) (C b),add_comm (C a) (C c),h.q.sum,h.q.rot.sum,h.q.rot.rot.sum] at k
  have kb := k (probe (C b))
  have kc := k (probe (C c))
  simp only [probe_same,probe_ne (h.inj.ne h.q.xy),probe_ne (h.inj.ne h.q.xz),
    probe_ne (h.inj.ne h.q.yz),probe_ne (h.inj.ne h.q.yz.symm),Nat.mul_zero,Nat.mul_one,
    Nat.zero_add,Nat.add_zero] at kb kc
  apply Edge_class <;> omega

end LC.LM

/-! ## LMOneEnd -/
namespace LC.LM
variable {V W : Type} {C : W → V → Bool} {a b c d e : W}
variable [Fintype W] [DecidableEq W] {A B : Graph W}


variable {s : W → Bool}

omit [Fintype W] [DecidableEq W] in
theorem Circuit.test (q : Circuit C s a b c) {v : Bool} (g : Simple A)
    (f : Mono3 A a b c v)
    (x y : W) (sx : s x = true) (sy : s y = true) (ne : x ≠ y) : A x y = v := by
  obtain ⟨ab,ac,bc⟩ := f
  rcases (q.support x).mp sx with mx|mx|mx <;> subst x <;>
    rcases (q.support y).mp sy with my|my|my <;> subst y <;>
    first | contradiction | assumption | rw [g.symm]; assumption

theorem Circuit.fill (q : Circuit C s a b c) (g : Simple A) (g' : Simple B)
    (i : Mono3 A a b c false) (j : Mono3 B a b c true)
    (eq : ∀ x y, s x = false ∨ s y = false → A x y = B x y) :
    Pure.Fill A B s := by
  refine ⟨g,g',q.size,?_,?_⟩
  · intro x y sx sy
    by_cases ne : x = y
    · subst y; exact g.diag _
    exact q.test g i x y sx sy ne
  intro x y
  by_cases ne : x = y
  · subst y; simp [g.diag,g'.diag]
  cases sx : s x
  · simp [sx,eq x y (.inl sx)]
  cases sy : s y
  · simp [sy,eq x y (.inr sy)]
  simp [sx,sy,ne,q.test g' j x y sx sy ne]

omit [Fintype W] [DecidableEq W] in
theorem Circuit.eq (q : Circuit C s a b c) (g : Simple A) (g' : Simple B)
    (i : SameLine A B a b c)
    (eq : ∀ x y, s x = false ∨ s y = false → A x y = B x y) : A = B := by
  obtain ⟨ab,ac,bc⟩ := i
  funext x y
  cases sx : s x
  · exact eq x y (.inl sx)
  cases sy : s y
  · exact eq x y (.inr sy)
  rcases (q.support x).mp sx with mx|mx|mx <;> subst x <;>
    rcases (q.support y).mp sy with my|my|my <;> subst y <;>
    first | rw [g.diag,g'.diag] | assumption | rw [g.symm,g'.symm]; assumption

variable [Fintype V] {R : V → Bool} {Z : V → V → Bool}

theorem One.complete (h : One C s a b c) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : A = B := by
  have eq := h.other_edges g g' t
  rcases h.synchronize g g' t with same|⟨l,r⟩|⟨l,r⟩
  · exact h.q.eq g g' same eq
  · exact (triangle_impossible h.m (h.q.fill g g' l r eq) h.q h.nz
      (fun _ y e => (h.inj e).symm ▸ g.diag y) t).elim
  exact (triangle_impossible h.m (h.q.fill g' g r l (fun x y e => (eq x y e).symm))
    h.q h.nz (fun _ y e => (h.inj e).symm ▸ g'.diag y) (R:=R) (Z:=Z)
    (fun F o => (t F o).symm)).elim

theorem distinct_line (m : Fintype.card W ≤ 5) (inj : Function.Injective C)
    (nz : ∀ x, C x ≠ nullC) (sum : addC (C a) (C b) = C c)
    (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : A = B := by
  classical
  by_cases two : ∃ i j k l n, Two C i j k l n
  · obtain ⟨_,_,_,_,_,u⟩ := two
    exact u.complete g g' t
  have unique : ∀ i j k l n, ¬ Two C i j k l n := by push_neg at two; exact two
  have ab : a ≠ b := by
    intro e; subst a; rw [add_self] at sum; exact nz _ sum.symm
  have ac : a ≠ c := by
    intro e; subst a
    have h := congrArg (addC (C c)) sum
    rw [add_invol,add_self] at h; exact nz _ h
  have bc : b ≠ c := by
    intro e; subst b
    rw [add_comm] at sum
    have h := congrArg (addC (C c)) sum
    rw [add_invol,add_self] at h; exact nz _ h
  have q : Circuit C (support3 a b c) a b c :=
    ⟨ab,ac,bc,by simp [support3],sum⟩
  exact One.complete ⟨q,m,inj,nz,unique⟩ g g' t

end LC.LM

/-! ## ZM -/
namespace LC.ZM
abbrev Col (V : Type) := V → Bool
def nilC : Col V := fun _ => false
variable {V W : Type}
variable {a b c : Col V} {C D : W → Col V} {T U : Graph W} {x y : W}

theorem comm (u v : Col V) : addC u v = addC v u := by
  funext i; exact Bool.xor_comm _ _

theorem assoc (u v w : Col V) : addC (addC u v) w = addC u (addC v w) := by
  funext i; exact Bool.xor_assoc _ _ _

@[simp] theorem zz (u : Col V) : addC u nilC = u := by funext i; simp [addC,nilC]
@[simp] theorem zzz (u : Col V) : addC nilC u = u := by rw [comm,zz]
@[simp] theorem dup (u : Col V) : addC u u = nilC := by funext i; simp [addC,nilC]
@[simp] theorem cancel (u v : Col V) : addC u (addC u v) = v := by rw [←assoc,dup,zzz]
@[simp] theorem cancel' (u v : Col V) : addC u (addC v u) = v := by rw [comm v u,cancel]

theorem inj (u : Col V) : Function.Injective (addC u) :=
  fun _ _ h => by simpa using congrArg (addC u) h

theorem moved (h : a ≠ nilC) (u : Col V) : addC a u ≠ u := by
  intro e
  rw [comm] at e
  exact h (inj u (e.trans (zz _).symm))

theorem zero_sum (u v : Col V) : addC u v = nilC ↔ u = v := by
  constructor
  · intro e; exact (inj u (e.trans (dup u).symm)).symm
  · intro e; rw [e,dup]

variable [Fintype W] [Fintype V]
noncomputable def cnt (C : W → Col V) (u : Col V) : ℤ := (freq C u : ℤ)
noncomputable def delta (C D : W → Col V) (u : Col V) := cnt D u - cnt C u

theorem cnt_nonneg (C : W → Col V) (u : Col V) : 0 ≤ cnt C u := Int.natCast_nonneg _
theorem cnt_mem (C : W → Col V) (x : W) : 1 ≤ cnt C (C x) := by
  classical
  have h : 0 < freq C (C x) := by
    unfold freq
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨x,Finset.mem_univ _,by simp⟩
  unfold cnt; omega

theorem cnt_sum (C : W → Col V) (l : Finset (Col V)) :
    ∑ a ∈ l, cnt C a ≤ (Fintype.card W : ℤ) := by
  classical
  have p : ∑ a ∈ l, freq C a ≤ Fintype.card W := by
    unfold freq
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : W, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [Finset.sum_ite_eq]
        split <;> omega
      _ = _ := by simp
  simp only [cnt,← Nat.cast_sum]
  omega

omit [Fintype V] in
theorem swap_indicator (u v w : Col V) [DecidableEq (Col V)] :
    (if addC u v = w then 1 else 0) + (if addC u v = addC u w then 1 else 0) =
    (if v = w then 1 else 0) + (if v = addC u w then 1 else 0) := by
  have e : addC u v = w ↔ v = addC u w :=
    ⟨fun h => by rw [←h,cancel],fun h => by rw [h,cancel]⟩
  simp only [e,(inj u).eq_iff,Nat.add_comm]

theorem shift (C : W → Col V) (T : Graph W) (x : W) (w : Col V) :
    delta C (pivotColors C T x) (addC (C x) w) = - delta C (pivotColors C T x) w := by
  classical
  have s :
      freq (pivotColors C T x) w + freq (pivotColors C T x) (addC (C x) w) =
      freq C w + freq C (addC (C x) w) := by
    unfold freq
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases e : T x i
    · simp [pivotColors,e]
    simpa only [pivotColors,e,if_true] using swap_indicator (C x) (C i) w
  unfold delta cnt
  omega

theorem center_nz (h : delta C (pivotColors C T x) nilC ≠ 0) : C x ≠ nilC := by
  intro e
  have s := shift C T x nilC
  rw [e,zz] at s
  omega

theorem post_center (h : Simple T) (C : W → Col V) (x : W) :
    1 ≤ cnt (pivotColors C T x) (C x) := by
  simpa only [pivotColors,h.diag,Bool.false_eq_true,if_false] using
    cnt_mem (pivotColors C T x) x

end LC.ZM

/-! ## PMPartition -/
namespace LC.Split
open ZM
variable {W V : Type} {A B : Graph W} {C D : W → Col V} {R : V → Bool} {z : V → Col V}
def twin (C : W → Col V) (A : Graph W) := fun D B => Ciso C D A B

theorem iso_ext (h : Ciso C D A B) : twin C A = twin D B := by
  obtain ⟨p,e,t⟩ := h
  funext c X
  apply propext
  constructor
  · rintro ⟨q,f,u⟩
    exact ⟨p.symm.trans q,fun x => by simpa [←e] using (e (p.symm x)).symm.trans (f _),
      fun x y => by simpa using (t (p.symm x) (p.symm y)).symm.trans (u _ _)⟩
  rintro ⟨q,f,u⟩
  exact ⟨p.trans q,fun x => (e x).trans (f _),fun x y => (t x y).trans (u _ _)⟩

abbrev Center (R : V → Bool) (W : Type) := Named R ⊕ W

def paint (C : W → Col V) (z : V → Col V) (A : Graph W) : Center R W → W → Col V
  | .inl i => actColor C (z i) i
  | .inr u => pivotColors C A u

variable [DecidableEq W]

def card (C : W → Col V) (A : Graph W) : Center R W → Graph W
  | .inl i => flip A (fun x => C x i)
  | .inr u => lc A u

variable [Fintype V] [Fintype W]

def Equal (R : V → Bool) (C : W → Col V) (z : V → Col V) (A B : Graph W) :=
  ∀ F, Obs F → Score R C z A F = Score R C z B F

theorem pair_cards (h : Equal R C z A B) :
    ∃ q : Equiv.Perm (Center R W), ∀ i,
    Ciso (paint C z A i) (paint C z B (q i)) (card C A i) (card C B (q i)) := by
  let f := fun (T : Graph W) (i : Center R W) => twin (paint C z T i) (card C T i)
  have t : ∀ g : ((W → Col V) → Graph W → Prop) → ℕ, (∑ i, g (f A i)) = (∑ i, g (f B i) : ℕ) := by
    intro g
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    exact h (fun c T => g (twin c T)) (fun _ _ _ _ e => congrArg g (iso_ext e))
  obtain ⟨p,u⟩ := perm_stat _ _ t
  refine ⟨p,fun i => ?_⟩
  change f A i (paint C z B (p i)) (card C B (p i))
  rw [u i]
  exact ⟨Equiv.refl _, fun _ => rfl,fun _ _ => rfl⟩

def filterC (P : W → Prop) (C : W → Col V) := fun x : Subtype P => C x
def sub (P : W → Prop) (A : Graph W) : Graph (Subtype P) := fun x y => A x y

omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem sub_simple (P : W → Prop) (a : Simple A) : Simple (sub P A) :=
  ⟨fun _ => a.diag _, fun _ _ => a.symm _ _⟩

omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem restrict_iso (P : W → Prop) (t : Ciso C D A B)
    (Q : Col V → Prop) (h : ∀ x, Q (C x) ↔ P x) (k : ∀ x, Q (D x) ↔ P x) :
    Ciso (filterC P C) (filterC P D) (sub P A) (sub P B) := by
  obtain ⟨p,e,a⟩ := t
  refine ⟨Equiv.subtypeEquiv p (fun x => (h x).symm.trans
    ((iff_of_eq (congrArg Q (e x))).trans (k _))),fun x => e x,fun x y => a x y⟩

theorem restrict_sum (P : W → Prop) (d : Equal R C z A B)
    (Q : Col V → Prop) (h : ∀ i : Center R W, ∀ x, Q (paint C z A i x) ↔ P x)
    (k : ∀ i : Center R W, ∀ x, Q (paint C z B i x) ↔ P x)
    {F : (Subtype P → Col V) → Graph (Subtype P) → ℕ} (o : Obs F) :
    (∑ i : Center R W, F (filterC P (paint C z A i)) (sub P (card C A i))) =
    (∑ i : Center R W, F (filterC P (paint C z B i)) (sub P (card C B i))) := by
  obtain ⟨p,v⟩ := pair_cards d
  conv_rhs => rw [← Equiv.sum_comp p]
  exact Finset.sum_congr rfl (fun i _ => o _ _ _ _ (restrict_iso _ (v i) Q (h i) (k _)))

end LC.Split

/-! ## PMSplit -/
namespace LC.Split
open ZM
variable {W V : Type} {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V}
abbrev Z (C : W → Col V) (x : W) := C x = nilC
abbrev N (C : W → Col V) (x : W) := C x ≠ nilC
def Apart (C : W → Col V) (A : Graph W) :=
  ∀ x y, Z C x → N C y → A x y = false
def Proper (C : W → Col V) (A : Graph W) :=
  ∀ x y, N C x → C x = C y → A x y = false

theorem marked_zero (C : W → Col V) (i : V) (b : Col V) (e : b i = false) (x : W) :
    actColor C b i x = nilC ↔ Z C x := by
  unfold actColor Z
  split
  · next q =>
      rw [zero_sum]
      constructor <;> intro t <;> rw [t] at q
      · rw [e] at q; contradiction
      contradiction
  exact Iff.rfl

variable [Fintype W] [Fintype V]
def Stable (C : W → Col V) (A : Graph W) :=
  ∀ x, freq (pivotColors C A x) nilC = freq C nilC

theorem stationary (g : Simple A) (a : Apart C A) (e : Stable C A) (x y : W) :
    pivotColors C A x y = nilC ↔ Z C y := by
  classical
  have old (v) (hv : Z C v) : pivotColors C A x v = nilC := by
    by_cases z : Z C x
    · simp [pivotColors,show C x = nilC from z,show C v = nilC from hv]
    simp [pivotColors,g.symm x v,a v x hv z,show C v = nilC from hv]
  refine ⟨?_,old y⟩
  intro ne
  by_contra k
  have f : freq C nilC < freq (pivotColors C A x) nilC := by
    unfold freq
    apply Finset.sum_lt_sum
    · intro i _
      by_cases q : C i = nilC
      · simp [q,old i q]
      simp [q]
    exact ⟨y,Finset.mem_univ _,by simp [ne, show C y ≠ nilC from k]⟩
  exact f.ne (e x).symm

theorem proper (g : Simple A) (a : Apart C A) (e : Stable C A) : Proper C A := by
  intro x y h l
  by_contra bad
  have z := (stationary g a e x y).mp (by simp [pivotColors,bad,l])
  exact h (l.trans z)

theorem stationary_card (g : Simple A) (a : Apart C A) (e : Stable C A)
    (m : ∀ i : Named R, z i i = false) (i : Center R W) (x : W) :
    paint C z A i x = nilC ↔ Z C x := by
  cases i with
  | inl j => exact marked_zero C _ _ (m j) _
  | inr u => exact stationary g a e u x

variable [DecidableEq W]
omit [Fintype V] [Fintype W] in
theorem cross_card (g : Simple A) (a : Apart C A) (i : Center R W)
    (x y : W) (hx : Z C x) (hy : N C y) : card C A i x y = false := by
  rcases i with j|u
  · simp [card,flip,a _ _ hx hy,show C x = nilC from hx,nilC]
  by_cases q : Z C u
  · simp [card,lc,a _ _ hx hy,a _ _ q hy]
  simp [card,lc,a _ _ hx hy,g.symm u x,a _ _ hx q]

theorem apart_transfer (g : Simple A) (a : Apart C A) (e : Stable C A)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B) (j : Named R) :
    Apart C B := by
  obtain ⟨p,t⟩ := pair_cards h
  obtain ⟨i,hi⟩ := p.surjective (.inl j)
  have w := t i
  rw [hi] at w
  obtain ⟨q,l,u⟩ := w
  have b (x : W) : Z C x ↔ Z C (q x) := by
    rw [← stationary_card g a e m i x,l]
    exact marked_zero C _ _ (m j) _
  intro x y hx hy
  obtain ⟨x,rfl⟩ := q.surjective x
  obtain ⟨y,rfl⟩ := q.surjective y
  have v := cross_card g a i x y ((b x).mpr hx) (fun t => hy ((b y).mp t))
  rw [u] at v
  simpa only [card,flip,show C (q x) = nilC from hx,nilC,Bool.and_false,
    Bool.false_and,Bool.xor_false] using v
end LC.Split

/-! ## UMFour -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem inc2 (g : Simple A) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = false) (t3 : A v w = false) :
    vol (lc A v) - vol A = 2 - 4 * (bit (A x y)) := by
  simp only [vol,t0,t1,t2,t3,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq,not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  ring


theorem inc3 (g : Simple A) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = true) (t3 : A v w = false) :
    vol (lc A v) - vol A = 6 - 4 * (bit (A x y) + bit (A x z) + bit (A y z)) := by
  simp only [vol,t0,t1,t2,t3,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq,not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  ring


theorem inc4 (g : Simple A) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = true) (t3 : A v w = true) :
    vol (lc A v) - vol A = 12 - 4 * (bit (A x y) + bit (A x z) + bit (A y z) + bit (A x w) + bit (A y w) + bit (A z w)) := by
  simp only [vol,t0,t1,t2,t3,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq,not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  ring

theorem even_complete (g : Simple A) (f : Fintype.card W = 5) (e : lc A v ≠ A)
    (par : ∃ t : ℤ, vol (lc A v) - vol A = 4*t) : ∀ w, w ≠ v → A v w = true := by
  obtain ⟨x,y,z,w,s,a,b⟩ := system_exists g f e
  obtain ⟨t,m⟩ := par
  have l : A v z = true ∧ A v w = true := by
    cases c : A v z <;> cases d : A v w
    · have := inc2 g s a b c d
      omega
    · have := inc3 g s.zwSwap a b d c
      omega
    · have := inc3 g s a b c d
      omega
    · simp
  intro i h
  rcases s.cases i with rfl|rfl|rfl|rfl|rfl
  · contradiction
  · exact a
  · exact b
  · exact l.1
  exact l.2

theorem degree_four (o : Obstacle A v r) (s : Axis v x y z w)
    (a : A v x = true) (b : A v y = true) (c : A v z = true) (d : A v w = true) : False := by
  have g := o.simple
  have p : ∃ t : ℤ, vol (lc A v) - vol A = 4 * t := by
    have t := inc4 g s a b c d
    exact ⟨3 - (bit (A x y) + bit (A x z) + bit (A y z) + bit (A x w) + bit (A y w) + bit (A z w)), by omega⟩
  have u := even_complete g s.card o.changed p
  have other {B D : Graph W} (g' : Simple B) (t : Both B D)
      (m : ∃ l : ℤ, vol D - vol B = 4 * l) :
      ∃ i, i ≠ v ∧ ∀ j, j ≠ i → B i j = true := by
    obtain ⟨i,j,h,e1,e2⟩ := t
    by_cases k : i = v
    · subst i
      exact ⟨_,Ne.symm h,even_complete g' s.card e2.1 (by rw [e2.2]; exact m)⟩
    exact ⟨_,k,even_complete g' s.card e1.1 (by rw [e1.2]; exact m)⟩
  obtain ⟨i,iv,hi⟩ := other g o.forward p
  obtain ⟨j,jv,hj⟩ := other (g.lc_simple v) o.backward (by
    obtain ⟨t,m⟩ := p
    exact ⟨-t,by omega⟩)
  by_cases h : i = j
  · subst j
    obtain ⟨k,kv,ki⟩ : ∃ k, k ≠ v ∧ k ≠ i := by
      by_cases ax : i = x
      · exact ⟨y,Ne.symm s.vy,by rw [ax]; exact Ne.symm s.xy⟩
      exact ⟨x,Ne.symm s.vx,Ne.symm ax⟩
    have t := hj k ki
    simp [lc,Ne.symm ki,hi k ki,u i iv,u k kv] at t
  have t := hj i h
  simp [lc,Ne.symm h,g.symm j i,hi j (Ne.symm h),u i iv,u j jv] at t

end LC.Shift

/-! ## UMEdge -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem degree_three_edge (o : Obstacle A v r) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = true) (t3 : A v w = false) (t4 : A x y = true) (t5 : A x z = false) (t6 : A y z = false) : False := by
  have g := o.simple
  have m := inc3 g s t0 t1 t2 t3
  simp only [t4,t5,t6,bit_f,bit_t,add_zero,mul_one] at m
  have e := conservation o.eq 1 vol_cast
  rw [m] at e
  have f : drift vol A - drift vol (lc A v) =
      2 * (-2 - 2 * bit (A z w) - 6 * (bit (A x w) * bit (A y w)) +
        6 * (bit (A x w) * bit (A z w)) + 6 * (bit (A y w) * bit (A z w))) := by
    simp only [drift,vol,t0,t1,t2,t3,t4,t5,t6,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring
  have c : A z w = true := by
    by_contra k
    rw [Bool.eq_false_iff.mpr k,bit_f,mul_zero (bit (A x w)),mul_zero (bit (A y w))] at f
    have t := bit_nonneg (A x w && A y w)
    rw [bit_and] at t
    omega
  rw [c,bit_t,mul_one (bit (A x w)),mul_one (bit (A y w))] at f
  have hr : (r : ℤ) = -4 - 6 * (bit (A x w) * bit (A y w)) + 6 * bit (A x w) + 6 * bit (A y w) := by
    omega
  -- The residual second moment is congruent to 2 modulo 4.
  have dist : drift sq A - drift sq (lc A v) - r * (sq (lc A v) - sq A) =
      10 - 8 * bit (A x w) - 8 * bit (A y w) + 12 * (bit (A x w) * bit (A y w)) := by
    rw [hr]
    simp only [c,drift,sq,t0,t1,t2,t3,t4,t5,t6,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring_nf
    simp only [bit_sq,bit_cube,bit_fourth,bit_fifth,bit_sixth]
    ring
  rw [conservation o.eq 2 sq_cast,sub_self] at dist
  omega

end LC.Shift

/-! ## UMIndependent -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem one_of_pair (a b : Bool) : 6 * (bit a * bit b) - 2 * (bit a + bit b) ≤ 2 := by
  have t : bit a * bit b ≤ bit a := by
    cases b
    · rw [bit_f,mul_zero]; exact bit_nonneg _
    · simp
  have u : bit a * bit b ≤ bit b := by
    cases a
    · rw [bit_f,zero_mul]; exact bit_nonneg _
    · simp
  have v : bit a ≤ 1 := by cases a <;> simp
  omega

theorem degree_three_independent (o : Obstacle A v r) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = true) (t3 : A v w = false) (t4 : A x y = false) (t5 : A x z = false) (t6 : A y z = false) : False := by
  have g := o.simple
  have lo := three_lower o s t0 t1 t2
  have m := inc3 g s t0 t1 t2 t3
  simp only [t4,t5,t6,bit_f,add_zero,mul_zero,sub_zero] at m
  have e := conservation o.eq 1 vol_cast
  rw [m] at e
  have f : drift vol A - drift vol (lc A v) =
      2 * (6 * (bit (A x w) * bit (A y w)) + 6 * (bit (A x w) * bit (A z w)) +
        6 * (bit (A y w) * bit (A z w)) -
         2 * (bit (A x w) + bit (A y w) + bit (A z w))) := by
    simp only [drift,vol,t0,t1,t2,t3,t4,t5,t6,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring
  -- A missing spoke would imply 3r ≤ 2.
  have a : A x w = true := by
    by_contra k
    rw [Bool.eq_false_iff.mpr k,bit_f,zero_mul,zero_mul] at f
    have := one_of_pair (A y w) (A z w)
    omega
  have b : A y w = true := by
    by_contra k
    rw [Bool.eq_false_iff.mpr k,bit_f,mul_zero,zero_mul (bit (A z w))] at f
    have := one_of_pair (A x w) (A z w)
    omega
  have c : A z w = true := by
    by_contra k
    rw [Bool.eq_false_iff.mpr k,bit_f,mul_zero (bit (A x w)),mul_zero (bit (A y w))] at f
    have := one_of_pair (A x w) (A y w)
    omega
  rw [a,b,c,bit_t] at f
  have hr : (r : ℤ) = 4 := by omega
  -- On K_{2,3} the second degree moment has nonzero residual.
  have dist : drift sq A - drift sq (lc A v) - r * (sq (lc A v) - sq A) = -18 := by
    rw [hr]
    simp only [a,b,c,drift,sq,t0,t1,t2,t3,t4,t5,t6,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring
  rw [conservation o.eq 2 sq_cast,sub_self] at dist
  omega

end LC.Shift

/-! ## UMTwo -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem v_two (o : Obstacle A v r) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = false) (t3 : A v w = false) (t4 : A x y = false) :
    (r : ℤ) = 6 * bit (A x z) * bit (A y z) + 6 * bit (A x w) * bit (A y w)
      - 1 - bit (A x z) - bit (A y z) - bit (A x w) - bit (A y w) := by
  have g := o.simple
  have m : vol (lc A v) - vol A = 2 := by
    simp only [vol,t0,t1,t2,t3,t4,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq,not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring
  have e := conservation o.eq 1 vol_cast
  rw [m] at e
  have f : drift vol A - drift vol (lc A v) =
      2 * (6 * bit (A x z) * bit (A y z) + 6 * bit (A x w) * bit (A y w)
      - 1 - bit (A x z) - bit (A y z) - bit (A x w) - bit (A y w)) := by
    simp only [drift,vol,t0,t1,t2,t3,t4,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq,not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring
  omega

end LC.Shift

/-! ## UMCrit -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem degree_two_critical (o : Obstacle A v r) (s : Axis v x y z w)
    (t0 : A v x = true) (t1 : A v y = true) (t2 : A v z = false) (t3 : A v w = false) (t4 : A x y = false) (t5 : A x z = true) (t6 : A y z = true) (t7 : A x w = false) : False := by
  have g := o.simple
  have hr := v_two o s t0 t1 t2 t3 t4
  simp only [t5,t6,t7,bit_f,bit_t,zero_mul,one_mul,mul_one] at hr
  have val : (r : ℤ) = 3 - bit (A y w) := by omega
  have dist : drift sq A - drift sq (lc A v) - r * (sq (lc A v) - sq A) =
      (2 - bit (A y w)) * (4 * bit (A z w) - 2) := by
    rw [val]
    simp only [drift,sq,t0,t1,t2,t3,t4,t5,t6,t7,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,
      bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring_nf
    simp only [bit_sq,bit_cube,bit_fourth,bit_fifth,bit_sixth]
    ring
  rw [conservation o.eq 2 sq_cast,sub_self,eq_comm,mul_eq_zero] at dist
  have q : bit (A y w) ≤ 1 := by cases A y w <;> simp
  omega

end LC.Shift

/-! ## UMD2 -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A : Graph W} {v x y z w : W} {r : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

/-- With a second common neighbour, the remaining point misses at least one
of the two endpoints. Their interchange preserves the setup. -/
theorem degree_two_common (o : Obstacle A v r) (s : Axis v x y z w)
    (a : A v x = true) (b : A v y = true) (c : A v z = false) (d : A v w = false)
    (q : A x y = false) (zx : A x z = true) (zy : A y z = true) : False := by
  by_cases h : A x w = false
  · exact degree_two_critical o s a b c d q zx zy h
  by_cases k : A y w = false
  · exact degree_two_critical o s.xySwap b a c d ((o.simple.symm _ _).trans q) zy zx k
  have u := v_two o s a b c d q
  have hi := o.upper
  simp [zx,zy,Bool.eq_true_of_not_eq_false h,Bool.eq_true_of_not_eq_false k] at u
  omega

/-- An edge-adding complement at a two-valent vertex demands at least
two common neighbours, by the first moment identity. -/
theorem degree_two (o : Obstacle A v r) (s : Axis v x y z w)
    (a : A v x = true) (b : A v y = true) (c : A v z = false) (d : A v w = false) : False := by
  have n := o.increases
  have e := inc2 o.simple s a b c d
  have q : A x y = false := by
    by_contra k
    rw [Bool.eq_true_of_not_eq_false k,bit_t] at e
    omega
  by_cases l : A x z = true ∧ A y z = true
  · exact degree_two_common o s a b c d q l.1 l.2
  by_cases m : A x w = true ∧ A y w = true
  · exact degree_two_common o s.zwSwap a b d c q m.1 m.2
  have u := v_two o s a b c d q
  have l' : (A x z && A y z) = false := Bool.eq_false_iff.mpr (fun h => l (Bool.and_eq_true _ _ |>.mp h))
  have m' : (A x w && A y w) = false := Bool.eq_false_iff.mpr (fun h => m (Bool.and_eq_true _ _ |>.mp h))
  rw [mul_assoc, ← bit_and, l',mul_assoc (6:ℤ) (bit (A x w)),←bit_and,m',bit_f] at u
  have h1 := bit_nonneg (A x z)
  have h2 := bit_nonneg (A y z)
  have h3 := bit_nonneg (A x w)
  have h4 := bit_nonneg (A y w)
  omega

end LC.Shift

/-! ## UM -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A C : Graph W} {v x y z w : W} {r : ℕ}

theorem bit_zero (a : Bool) (t : bit a = 0) : a = false := by
  cases a
  · rfl
  · simp at t

/-- Nonnegative edge change in the three-valent case leaves only
an independent neighbourhood or a single edge up to relabelling. -/
theorem degree_three (o : Obstacle A v r) (s : Axis v x y z w)
    (a : A v x = true) (b : A v y = true) (c : A v z = true) (d : A v w = false) : False := by
  have n := o.increases
  have e := inc3 o.simple s a b c d
  have q := bit_nonneg (A x y)
  have l := bit_nonneg (A x z)
  have m := bit_nonneg (A y z)
  by_cases h : A x y = true
  · rw [h,bit_t] at e
    exact degree_three_edge o s a b c d h (bit_zero _ (by omega)) (bit_zero _ (by omega))
  have u := Bool.eq_false_iff.mpr h
  by_cases j : A x z = true
  · rw [j,bit_t] at e
    have t : A z y = false := (o.simple.symm _ _).trans (bit_zero _ (by omega))
    exact degree_three_edge o s.yzSwap a c b d j u t
  have k := Bool.eq_false_iff.mpr j
  by_cases p : A y z = true
  · exact degree_three_edge o s.xzSwap c b a d ((o.simple.symm _ _).trans p)
      ((o.simple.symm _ _).trans k) ((o.simple.symm _ _).trans u)
  exact degree_three_independent o s a b c d u k (Bool.eq_false_iff.mpr p)

theorem no_obstacle (o : Obstacle A v r) : False := by
  obtain ⟨x,y,z,w,s,a,b⟩ := system_exists o.simple o.order o.changed
  cases c : A v z <;> cases d : A v w
  · exact degree_two o s a b c d
  · exact degree_three o s.zwSwap a b d c
  · exact degree_three o s a b c d
  exact degree_four o s a b c d

theorem monotone_recovery (g : Simple A) (eq : EqAug A C r) (le : vol A ≤ vol C)
    (n : Fintype.card W ≤ 5) (lo : 2 ≤ r) : U A C := by
  by_contra ne
  obtain ⟨_,o⟩ := make_obstacle g eq le ne lo n
  exact no_obstacle o

/-- Lemma 6.1. The ordinary deck augmented by r copies of its source,
for any r ≥ 2, determines every unlabelled graph of order at most 5. -/
theorem uncolored_five (a : Simple A) (c : Simple C) (eq : EqAug A C r)
    (n : Fintype.card W ≤ 5) (lo : 2 ≤ r) : U A C := by
  rcases le_total (vol A) (vol C) with h|h
  · exact monotone_recovery a eq h n lo
  exact (monotone_recovery c eq.sym h n lo).symm

end LC.Shift

/-! ## PMRestrict -/
namespace LC.Split
open ZM Shift
variable {W V : Type} {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V}
variable [DecidableEq W]

theorem sub_lc (P : W → Prop) (A : Graph W) (x : Subtype P) :
    sub P (lc A x) = lc (sub P A) x := by
  funext i j; simp [sub,lc,Subtype.val_injective.ne_iff]

variable [Fintype V] [Fintype W]

omit [DecidableEq W] in
theorem divide_sum (C : W → Col V) (f : W → ℕ) :
    (∑ u, f u) = (∑ x : Subtype (Z C), f x) + ∑ x : Subtype (N C), f x :=
  (Fintype.sum_subtype_add_sum_subtype (Z C) f).symm

theorem view_zero (R : V → Bool) (g : Simple A) (a : Apart C A)
    (f : Graph (Subtype (Z C)) → ℕ) :
    (∑ i : Center R W, f (sub (Z C) (card C A i))) =
    (Fintype.card (Named R) + Fintype.card (Subtype (N C))) * f (sub (Z C) A) +
      ∑ x, f (lc (sub (Z C) A) x) := by
  have j (i : Named R) : sub (Z C) (card C A (Sum.inl i)) = sub (Z C) A := by
    funext x y; simp [card,sub,flip,show C x = nilC from x.property,nilC]
  have u (i : Subtype (N C)) :
      sub (Z C) (card C A (Sum.inr i : Center R W)) = sub (Z C) A := by
    funext x y; simp [card,sub,lc,g.symm i.val x.val,a _ _ x.property i.property]
  have v (i : Subtype (Z C)) :
      sub (Z C) (card C A (Sum.inr i : Center R W)) = lc (sub (Z C) A) i :=
    sub_lc _ _ _
  rw [Fintype.sum_sum_type,divide_sum C]
  simp only [j,u,v,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,add_mul]
  omega

theorem zero_iso (g : Simple A) (g' : Simple B) (a : Apart C A) (a' : Apart C B)
    (e : Stable C A) (e' : Stable C B)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B)
    (lo : 2 ≤ Fintype.card (Named R)) (sm : Fintype.card W ≤ 5) :
    U (sub (Z C) A) (sub (Z C) B) := by
  apply uncolored_five (sub_simple _ g) (sub_simple _ g')
      (r:=Fintype.card (Named R) + Fintype.card (Subtype (N C)))
  · intro f hf
    have obs : Obs (fun (_ : Subtype (Z C) → Col V) T => f T) := by
      rintro _ _ X Y ⟨p,_,u⟩
      exact hf _ _ ⟨p,by simp,u⟩
    have t := restrict_sum (Z C) h (fun v => v = nilC)
      (stationary_card g a e m) (stationary_card g' a' e' m) obs
    rw [←view_zero R g a,←view_zero R g' a']
    exact t
  · exact (Fintype.card_le_of_injective _ (@Subtype.val_injective W (Z C))).trans sm
  omega

def Residue (R : V → Bool) (C : W → Col V) (z : V → Col V)
    (A B : Graph W) (r : ℕ) :=
  ∀ F, Obs F → Score R C z A F + r * F C A = Score R C z B F + r * F C B

theorem view_nonzero (R : V → Bool) (z : V → Col V) (a : Apart C A)
    (F : (Subtype (N C) → Col V) → Graph (Subtype (N C)) → ℕ) :
    (∑ i : Center R W, F (filterC (N C) (paint C z A i)) (sub (N C) (card C A i))) =
    Score R (filterC (N C) C) z (sub (N C) A) F +
      Fintype.card (Subtype (Z C)) * F (filterC (N C) C) (sub (N C) A) := by
  have j (i : Named R) : sub (N C) (card C A (Sum.inl i)) =
      flip (sub (N C) A) (fun x => C x i) := by
    funext x y; simp [card,sub,flip,Subtype.val_injective.ne_iff]
  have v (i : Subtype (Z C)) :
      sub (N C) (card C A (Sum.inr i : Center R W)) = sub (N C) A := by
    funext x y; simp [card,sub,lc,a _ _ i.property x.property]
  have t (i : Subtype (Z C)) :
      filterC (N C) (paint C z A (Sum.inr i : Center R W)) = filterC (N C) C := by
    funext x; simp [filterC,paint,pivotColors,a _ _ i.property x.property]
  have u (i : Subtype (N C)) :
      sub (N C) (card C A (Sum.inr i : Center R W)) = lc (sub (N C) A) i :=
    sub_lc _ _ _
  rw [Fintype.sum_sum_type,divide_sum C]
  simp only [j,v,t,u,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  rw [add_comm (Fintype.card _ * _),←add_assoc]
  rfl

theorem residue (g : Simple A) (g' : Simple B) (a : Apart C A) (a' : Apart C B)
    (e : Stable C A) (e' : Stable C B)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B) :
    Residue R (filterC (N C) C) z (sub (N C) A) (sub (N C) B)
      (Fintype.card (Subtype (Z C))) := by
  intro F o
  rw [←view_nonzero R z a,←view_nonzero R z a']
  exact restrict_sum (N C) h (fun v => v ≠ nilC)
    (fun i x => not_congr (stationary_card g a e m i x))
    (fun i x => not_congr (stationary_card g' a' e' m i x)) o

end LC.Split

/-! ## PMFresh -/
namespace LC
variable {V W : Type} [Fintype V] [Fintype W]
  {C : W → V → Bool} {T U : Graph W} {x y z v : W}

def Fresh (C : W → V → Bool) := ∀ x y, x ≠ y → ∀ z, addC (C x) (C y) ≠ C z

omit [Fintype V] [Fintype W] in
theorem cancelC {a b c : V → Bool} (eq : addC a c = addC b c) : a = b := by
  funext i
  have q := congrFun eq i
  simp only [addC] at q
  cases u : c i <;> simp only [u,Bool.xor_false,Bool.xor_true] at q
  · exact q
  · simpa only [Bool.not_not] using congrArg Bool.not q

omit [Fintype W] [Fintype V] in
theorem missing_color (g : Simple T) (fresh : Fresh C) (inj : Function.Injective C) :
    T x v = false ↔ ∃ t, pivotColors C T x t = C v := by
  constructor
  · intro e; exact ⟨v,by simp [pivotColors,e]⟩
  rintro ⟨t,et⟩
  unfold pivotColors at et
  split at et
  next e =>
    have n : x ≠ t := by rintro rfl; simp [g.diag] at e
    exact (fresh _ _ n _ et).elim
  next e =>
    obtain rfl := inj et
    simpa using e

theorem same_row (g : Simple T) (h : Simple U) (fresh : Fresh C) (inj : Function.Injective C)
    (mm : freq (pivotColors C T x) = freq (pivotColors C U y)) :
    T x = U y := by
  funext t
  have eq : T x t = false ↔ U y t = false := by
    rw [missing_color g fresh inj,missing_color h fresh inj]
    constructor
    · rintro ⟨a,ha⟩
      rw [←ha]
      exact freq_support mm a
    · rintro ⟨a,ha⟩
      rw [←ha]
      exact freq_support mm.symm a
  cases l : T x t <;> cases r : U y t <;> simp [l,r] at eq ⊢

theorem paired (g : Simple T) (h : Simple U) (fresh : Fresh C) (inj : Function.Injective C)
    (mm : freq (pivotColors C T x) = freq (pivotColors C U y))
    (ne : x ≠ y) (ev : T x v = true) :
    ∃ w, T x w = true ∧ v ≠ w ∧ addC (C x) (C v) = addC (C y) (C w) := by
  obtain ⟨w,m⟩ := freq_support mm v
  have xv : x ≠ v := by rintro rfl; simp [g.diag] at ev
  unfold pivotColors at m
  rw [if_pos ev] at m
  split at m
  next e =>
    refine ⟨w, by rw [same_row g h fresh inj mm,e],?_,m.symm⟩
    rintro rfl
    exact ne (inj (cancelC m.symm))
  next => exact (fresh _ _ xv _ m.symm).elim

omit [Fintype V] in
theorem no_six (k : Fintype.card W ≤ 5) (x y z v w t : W)
    (xy : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (xw : x ≠ w)
    (yz : y ≠ z) (yv : y ≠ v) (yw : y ≠ w) (zv : z ≠ v)
    (zw : z ≠ w) (vw : v ≠ w) (xt : x ≠ t) (zt : z ≠ t) (vt : v ≠ t) :
    t = y ∨ t = w := by
  classical
  by_contra bad
  have ty : t ≠ y := fun e => bad (.inl e)
  have tw : t ≠ w := fun e => bad (.inr e)
  have l := Finset.card_le_univ ({x,y,z,v,w,t} : Finset W)
  simp [xy,xz,xv,xw,xt,yz,yv,yw,Ne.symm ty,zv,zw,zt,vw,vt,Ne.symm tw] at l
  omega

omit [Fintype V] [Fintype W] in
theorem cancel_three {a b c d e : V → Bool}
    (m : addC a c = addC b d)
    (n : addC e b = addC a d ∨ addC e d = addC a b) : c = e := by
  have u := congrArg (addC a) m
  rw [ZM.cancel] at u
  rcases n with n|n
  · have t := congrArg (fun x => addC x b) n
    simp only [← ZM.assoc] at t
    rw [ZM.assoc,ZM.dup,ZM.zz,ZM.assoc,ZM.comm d b] at t
    exact u.trans t.symm
  · have t := congrArg (fun x => addC x d) n
    simp only [ZM.assoc,ZM.dup,ZM.zz] at t
    exact u.trans t.symm

theorem row_force (g : Simple T) (h : Simple U) (fresh : Fresh C) (inj : Function.Injective C)
    (k : Fintype.card W ≤ 5) (p : Equiv.Perm W)
    (mm : ∀ x, freq (pivotColors C T x) = freq (pivotColors C U (p x)))
    (ev : T x v = true) : U x v = true := by
  let y := p x
  let z := p.symm x
  have rows (a : W) := same_row g h fresh inj (mm a)
  have rx : T x = U y := rows x
  have rz : T z = U x := by simpa [z] using rows z
  by_contra bad
  have xy : x ≠ y := by intro e; rw [←e] at rx; exact bad (rx ▸ ev)
  have xz : x ≠ z := by
    intro e
    have l := congrArg p e
    exact xy (by simpa [y,z] using l.symm)
  have xv : x ≠ v := by rintro rfl; simp [g.diag] at ev
  have yv : y ≠ v := by intro e; rw [rx,←e,h.diag] at ev; contradiction
  have zv : z ≠ v := by intro e; rw [←e,g.symm x z,rz,h.diag] at ev; contradiction
  obtain ⟨w,ew,vw,l⟩ := paired g h fresh inj (mm x) xy ev
  have xw : x ≠ w := by intro e; rw [←e,g.diag] at ew; contradiction
  have yw : y ≠ w := by intro e; rw [rx,←e,h.diag] at ew; contradiction
  have zw : z ≠ w := by intro e; rw [←e,g.symm x z,rz,h.diag] at ew; contradiction
  have pv : T z (p v) = true := by rw [rz,h.symm,←rows v,g.symm,ev]
  have zl : p z = x := p.apply_symm_apply _
  have mz := mm z
  rw [zl] at mz
  obtain ⟨t,et,vt,s⟩ := paired g h fresh inj mz (Ne.symm xz) pv
  have yz : y ≠ z := by
    intro e
    have absent : T z w ≠ true := by
      intro ez
      obtain ⟨j,ej,_,l'⟩ := paired g h fresh inj mz (Ne.symm xz) ez
      rw [←e] at l'
      have same : C v = C j := by
        apply cancelC (c:=C x)
        have c (a b : V → Bool) : addC a b = addC b a := by
          funext i; exact Bool.xor_comm _ _
        rw [c (C v),c (C j)]
        exact l.trans l'
      rw [←inj same,rz] at ej
      exact bad ej
    have avoid (a : W) (ha : T z a = true) :
        x ≠ a ∧ z ≠ a ∧ v ≠ a ∧ w ≠ a := by
      refine ⟨?_,?_,?_,?_⟩
      · intro q; rw [←q,rz,h.diag] at ha; contradiction
      · intro q; rw [←q,g.diag] at ha; contradiction
      · intro q; rw [←q,rz] at ha; contradiction
      · intro q; rw [←q] at ha; contradiction
    obtain ⟨q1,q2,q3,q4⟩ := avoid _ pv
    obtain ⟨s1,s2,s3,s4⟩ := avoid _ et
    rcases no_six k x z v w (p v) t xz xv xw q1 zv zw q2 vw q3 q4 s1 s3 s4 with j|j
    · exact s2 j.symm
    · exact vt j.symm
  have range (u : W) (e : T z u = true) : u = y ∨ u = w := by
    apply no_six k x y z v w u xy xz xv xw yz yv yw zv zw vw
    · intro q; rw [←q,rz,h.diag] at e; contradiction
    · intro q; rw [←q,g.diag] at e; contradiction
    · intro q; rw [←q,rz] at e; contradiction
  have n : addC (C z) (C y) = addC (C x) (C w) ∨
      addC (C z) (C w) = addC (C x) (C y) := by
    rcases range _ pv with e|e <;> rcases range _ et with q|q <;> rw [e,q] at s
    · exact (vt (e.trans q.symm)).elim
    · exact .inl s
    · exact .inr s
    · exact (vt (e.trans q.symm)).elim
  exact zv (inj (cancel_three l n)).symm
theorem no_line_iso [DecidableEq V] {R : V → Bool} {G H : Graph V}
    (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : wt (fun x => !R x) ≤ 5)
    (e : Frame R W) (s : Fresh (palette e G)) (inj : Function.Injective (palette e G)) :
    Iso R G H := by
  have n : Fintype.card W ≤ 5 := by rw [Fintype.card_congr e,card_free]; exact k
  obtain ⟨f,a⟩ := align_frame g h d r k e
  obtain ⟨p,m⟩ := match_colors g h d a
  have back (x : W) : freq (pivotColors (palette e G) (part f H) x) =
      freq (pivotColors (palette e G) (part e G) (p.symm x)) := by simpa using (m (p.symm x)).symm
  refine glue g h (fun _ _ r1 r2 => fixed_graph g h d r1 r2) e f (Equiv.refl _)
    (fun i ri x => congrFun (a i ri) x) ?_
  intro x y
  change part e G x y = part f H x y
  have u := row_force (g.part_simple e) (h.part_simple f) s inj n p m (x:=x) (v:=y)
  have v := row_force (h.part_simple f) (g.part_simple e) s inj n p.symm back (x:=x) (v:=y)
  cases b1 : part e G x y <;> cases b2 : part f H x y <;> simp [b1,b2] at u v ⊢
end LC

/-! ## PMJoin -/
namespace LC.Split
open ZM Shift
variable {W V : Type} {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V}
variable [DecidableEq W] [Fintype W] [Fintype V]

omit [DecidableEq W] [Fintype W] in
theorem join (a : Apart C A) (b : Apart C B) (g : Simple A) (g' : Simple B)
    (e : U (sub (Z C) A) (sub (Z C) B))
    (f : Ciso (filterC (N C) C) (filterC (N C) C) (sub (N C) A) (sub (N C) B)) :
    Ciso C C A B := by
  obtain ⟨p,_,w⟩ := e
  obtain ⟨q,m,v⟩ := f
  let s := Equiv.sumCompl (Z C)
  let d := s.symm.trans ((Equiv.sumCongr p q).trans s)
  have zero (x : Subtype (Z C)) : d x = (p x).val := by
    simp [d,s,Equiv.sumCompl]
    rw [dif_pos (show Z C x from x.property)]
    rfl
  have nz (x : Subtype (N C)) : d x = (q x).val := by
    have n : ¬Z C x := x.property
    simp [d,s,Equiv.sumCompl,n]
  have all (x : W) : (∃ u : Subtype (Z C), u.val = x) ∨ (∃ u : Subtype (N C), u.val = x) :=
    if t : Z C x then .inl ⟨⟨x,t⟩,rfl⟩ else .inr ⟨⟨x,t⟩,rfl⟩
  refine ⟨d,?_,?_⟩
  · intro x
    rcases all x with ⟨u,rfl⟩|⟨u,rfl⟩
    · rw [zero]; exact (show C u = nilC from u.property).trans (p u).property.symm
    rw [nz]; exact m _
  intro x y
  rcases all x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases all y with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [zero,zero]; exact w _ _
  · rw [zero,nz,a _ _ i.property j.property,b _ _ (p i).property (q j).property]
  · rw [nz,zero,g.symm,g'.symm,a _ _ j.property i.property,b _ _ (p j).property (q i).property]
  rw [nz,nz]; exact v _ _

theorem color_permute {r : ℕ} (d : Residue R C z A B r) :
    ∃ p : Equiv.Perm W, ∀ x, freq (pivotColors C A x) = freq (pivotColors C B (p x)) := by
  classical
  apply perm_stat (fun u => freq (pivotColors C A u)) (fun u => freq (pivotColors C B u))
  intro f
  have w : Obs (fun (D : W → Col V) (_ : Graph W) => f (freq D)) := by
    rintro a b _ _ ⟨p,t,_⟩
    apply congrArg f
    funext c
    simp only [freq,t]
    exact Equiv.sum_comp p (fun i => if b i = c then 1 else 0)
  exact Nat.add_left_cancel (Nat.add_right_cancel (d _ w))

theorem fresh_step {r : ℕ} (d : Residue R C z A B r)
    (g : Simple A) (g' : Simple B) (n : Fintype.card W ≤ 5) (s : Fresh C)
    (inj : Function.Injective C) : Ciso C C A B := by
  obtain ⟨p,m⟩ := color_permute d
  have back (x : W) : freq (pivotColors C B x) =
      freq (pivotColors C A (p.symm x)) := by simpa using (m (p.symm x)).symm
  refine ⟨Equiv.refl _,fun _ => rfl,?_⟩
  intro x y
  change A x y = B x y
  have u := row_force g g' s inj n p m (x:=x) (v:=y)
  have v := row_force g' g s inj n p.symm back (x:=x) (v:=y)
  apply Bool.eq_iff_iff.mpr
  exact ⟨u,v⟩

def IndependentStep (V W : Type) [Fintype V] [Fintype W] [DecidableEq W] :=
  ∀ (R : V → Bool) (C : W → Col V) (z : V → Col V) (A B : Graph W) (r : ℕ),
    Simple A → Simple B → (∀ x, N C x) → Proper C A → Proper C B →
    (∀ i : Named R, z i i = false) → 2 ≤ Fintype.card (Named R) →
    Fintype.card W + r ≤ 5 → Residue R C z A B r →
    (¬Fresh C ∨ ¬Function.Injective C) → Ciso C C A B

theorem detached_step (g : Simple A) (g' : Simple B) (a : Apart C A)
    (e : Stable C A) (e' : Stable C B) (m : ∀ i : Named R, z i i = false)
    (h : Equal R C z A B) (lo : 2 ≤ Fintype.card (Named R)) (sm : Fintype.card W ≤ 5)
    (step : IndependentStep V (Subtype (N C))) : Ciso C C A B := by
  obtain ⟨i⟩ : Nonempty (Named R) := Fintype.card_pos_iff.mp (by omega)
  have b := apart_transfer g a e m h i
  have f := residue g g' a b e e' m h
  have l := sub_simple (N C) g
  have t := sub_simple (N C) g'
  have size : Fintype.card (Subtype (N C)) + Fintype.card (Subtype (Z C)) ≤ 5 := by
    have q := Fintype.card_congr (Equiv.sumCompl (Z C))
    rw [Fintype.card_sum] at q
    rw [add_comm,show _ = Fintype.card W from q]
    exact sm
  apply join a b g g' (zero_iso g g' a b e e' m h lo sm)
  by_cases bad : ¬Fresh (filterC (N C) C) ∨ ¬Function.Injective (filterC (N C) C)
  · exact step _ _ _ _ _ _ l t (fun x => x.property)
      (fun x y => proper g a e x y) (fun x y => proper g' b e' x y) m lo size f bad
  exact fresh_step f l t (by omega) (Classical.byContradiction (fun u => bad (.inl u)))
    (Classical.byContradiction (fun u => bad (.inr u)))
end LC.Split

/-! ## PMExtra -/
namespace LC.Split
open ZM
variable {W V : Type} [DecidableEq W] [Fintype V] [Fintype W]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

def more (R : V → Bool) (r : ℕ) : V ⊕ Fin r → Bool := Sum.elim R (fun _ => true)
def emb (r : ℕ) (a : Col V) : Col (V ⊕ Fin r) := Sum.elim a (fun _ => false)
def extend (z : V → Col V) (r : ℕ) : V ⊕ Fin r → Col (V ⊕ Fin r) :=
  Sum.elim (fun i => emb r (z i)) (fun _ => nilC)
def rich (C : W → Col V) (r : ℕ) : W → Col (V ⊕ Fin r) := fun x => emb r (C x)

omit [Fintype V] in
theorem emb_add (a b : Col V) (r : ℕ) :
    emb r (addC a b) = addC (emb r a) (emb r b) := by
  funext i
  cases i <;> rfl

def indexE (R : V → Bool) (r : ℕ) : Named (more R r) ≃ Named R ⊕ Fin r where
  toFun i := match i with
    | ⟨Sum.inl x,h⟩ => Sum.inl ⟨x,h⟩
    | ⟨Sum.inr j,_⟩ => Sum.inr j
  invFun x := match x with
    | Sum.inl i => ⟨Sum.inl i.val,i.property⟩
    | Sum.inr j => ⟨Sum.inr j,rfl⟩
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

theorem add_score (R : V → Bool) (C : W → Col V) (z : V → Col V) (A : Graph W)
    (r : ℕ) (F : (W → Col (V ⊕ Fin r)) → Graph W → ℕ) :
    Score (more R r) (rich C r) (extend z r) A F =
    Score R C z A (fun D => F (rich D r)) + r * F (rich C r) A := by
  let f := fun i : Named (more R r) =>
    F (actColor (rich C r) (extend z r i) i) (flip A (fun x => rich C r x i))
  have a (i : Named R) : f ((indexE R r).symm (.inl i)) =
      F (rich (actColor C (z i) i) r) (flip A (fun x => C x i)) := by
    change F (actColor (rich C r) (emb r (z i)) (Sum.inl i.val)) _ = _
    congr 1
    funext x
    change (if C x i then addC (emb r (C x)) _ else _) = emb r _
    simp only [actColor,apply_ite (emb r),emb_add,rich]
  have b (i : Fin r) : f ((indexE R r).symm (.inr i)) = F (rich C r) A := by
    change F (actColor (rich C r) nilC (Sum.inr i)) (flip A (fun _ => false)) = _
    have q : flip A (fun _ => false) = A := by funext x y; simp [flip]
    rw [q]
    rfl
  have c (u : W) : pivotColors (rich C r) A u = rich (pivotColors C A u) r := by
    funext x
    simp only [rich,pivotColors,apply_ite (emb r),emb_add]
  unfold Score
  rw [← Equiv.sum_comp (indexE R r).symm f,Fintype.sum_sum_type]
  simp only [a,b,c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  omega

theorem extra (d : Residue R C z A B r) :
    Equal (more R r) (rich C r) (extend z r) A B := by
  intro F o
  rw [add_score,add_score]
  apply d
  rintro D E X Y ⟨p,h,t⟩
  exact o _ _ _ _ ⟨p,fun x => congrArg (emb r) (h x),t⟩

theorem injective_step (g : Simple A) (g' : Simple B)
    (nz : ∀ x, N C x) (injC : Function.Injective C)
    (k : Fintype.card W ≤ 5) (d : Residue R C z A B r) : Ciso C C A B := by
  by_cases fresh : Fresh C
  · exact fresh_step d g g' k fresh injC
  unfold Fresh at fresh
  push_neg at fresh
  obtain ⟨a,b,_,c,h⟩ := fresh
  have inj : Function.Injective (rich C r) := fun x y e =>
    injC (funext (fun i => congrFun e (.inl i)))
  have n (x) : rich C r x ≠ LM.nullC := fun e => nz x (funext fun i => congrFun e (.inl i))
  have q : addC (rich C r a) (rich C r b) = rich C r c := by rw [rich,rich,rich,←emb_add,h]
  have t := LM.distinct_line k inj n q g g' (extra d)
  exact ⟨Equiv.refl _,fun _ => rfl,by rw [t]; intros; rfl⟩
end LC.Split

/-! ## PMProfile -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype V] [Fintype W] {A B : Graph W}
  {C : W → Col V} {R : V → Bool} {z : V → Col V}

noncomputable def neigh (C : W → Col V) (A : Graph W) (x : W) (c : Col V) :=
  ∑ y, if A x y = true ∧ C y = c then 1 else (0 : ℕ)

theorem transfer (C : W → Col V) (A : Graph W) (x : W) (c : Col V) :
    freq (pivotColors C A x) c + neigh C A x c =
      freq C c + neigh C A x (addC (C x) c) := by
  classical
  simp only [freq,neigh,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have u : addC (C x) (C y) = c ↔ C y = addC (C x) c := by
    rw [←(inj (C x)).eq_iff (a:=C y) (b:=addC (C x) c),cancel]
  cases t : A x y
  · simp [pivotColors,t]
  simp [pivotColors,t,u,Nat.add_comm]

theorem local_balance (h : Stable C A) (x : W) : neigh C A x nilC = neigh C A x (C x) := by
  have t := transfer C A x nilC
  rw [h,zz] at t
  exact Nat.add_left_cancel t

theorem neighbor_iff (c : Col V) (x : W) :
    0 < neigh C A x c ↔ ∃ y, A x y = true ∧ C y = c := by
  classical
  constructor
  · intro h
    by_contra bad
    have k (y) : ¬ (A x y = true ∧ C y = c) := fun q => bad ⟨y,q⟩
    simp [neigh,k] at h
  rintro ⟨y,e,t⟩
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨y,Finset.mem_univ _,by simp [e,t]⟩

theorem cross_pair (g : Simple A) (a : Stable C A) (h : ¬ Apart C A) :
    ∃ x y w, N C x ∧ C x = C y ∧ Z C w ∧ A x y = true ∧ A x w = true := by
  unfold Apart at h
  push_neg at h
  obtain ⟨w,x,hw,hx,e⟩ := h
  have ex : A x w = true := by simpa [g.symm x w] using e
  have l : 0 < neigh C A x nilC := (neighbor_iff _ _).mpr ⟨w,ex,hw⟩
  rw [local_balance a] at l
  obtain ⟨y,ey,ty⟩ := (neighbor_iff _ _).mp l
  exact ⟨x,y,w,hx,ty.symm,hw,ey,ex⟩

theorem scarce (g : Simple A) (a : Stable C A) (h : ¬ Apart C A) :
    2 ≤ Fintype.card (Subtype (N C)) ∧ 1 ≤ Fintype.card (Subtype (Z C)) := by
  obtain ⟨x,y,w,hx,xy,hw,ey,_⟩ := cross_pair g a h
  have ne : x ≠ y := by rintro rfl; rw [g.diag] at ey; contradiction
  let u : Subtype (N C) := ⟨x,hx⟩
  let v : Subtype (N C) := ⟨y,fun t => hx (xy.trans t)⟩
  have ht : 1 < Fintype.card (Subtype (N C)) :=
    Fintype.one_lt_card_iff.mpr ⟨u,v,fun t => ne (congrArg Subtype.val t)⟩
  exact ⟨ht,Fintype.card_pos_iff.mpr ⟨⟨w,hw⟩⟩⟩

theorem singleton_zero (g : Simple A) (a : Stable C A) (x : W)
    (f : ∀ y, C y = C x → y = x) (w : W) (h : Z C w) : A x w = false := by
  by_contra bad
  have l : 0 < neigh C A x nilC := (neighbor_iff _ _).mpr ⟨w,by simpa using bad,h⟩
  rw [local_balance a] at l
  obtain ⟨y,ey,ty⟩ := (neighbor_iff _ _).mp l
  rw [f _ ty,g.diag] at ey
  contradiction

theorem two_exhaust {S : W → Prop} [DecidablePred S] (n : Fintype.card (Subtype S) = 2)
    {x y : W} (hx : S x) (hy : S y) (e : x ≠ y) (u : W) (hu : S u) :
    u = x ∨ u = y := by
  classical
  by_contra t
  let a : Subtype S := ⟨x,hx⟩
  let b : Subtype S := ⟨y,hy⟩
  let c : Subtype S := ⟨u,hu⟩
  have ab : a ≠ b := fun d => e (congrArg Subtype.val d)
  have ca : c ≠ a := fun d => t (.inl (congrArg Subtype.val d))
  have cb : c ≠ b := fun d => t (.inr (congrArg Subtype.val d))
  have q := Finset.card_le_univ ({c,a,b} : Finset (Subtype S))
  simp [ca,cb,ab,n] at q

end LC.Split

/-! ## PMIndependent -/
namespace LC.Split
open ZM
variable {W V : Type} [DecidableEq W] [Fintype W] [Fintype V]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem far (s : Fresh C) (nz : ∀ x, N C x) (x y z : W) : addC (C x) (C y) ≠ C z := by
  by_cases e : x = y
  · subst y; rw [dup]; exact Ne.symm (nz z)
  exact s x y e z

omit [DecidableEq W] in
theorem no_neighbor (A : Graph W) (s : Fresh C) (nz : ∀ x, N C x) (x y : W) :
    neigh C A x (addC (C x) (C y)) = 0 := by
  classical
  have h (v) : C v ≠ addC (C x) (C y) := Ne.symm (far s nz x y v)
  simp [neigh,h]

theorem neighbor_match (s : Fresh C) (nz : ∀ x, N C x) (d : Residue R C z A B r) :
    ∃ p : Equiv.Perm W, ∀ x,
      neigh C A x = neigh C B (p x) ∧
      ∀ a, neigh C A x (addC (C x) a) = neigh C B (p x) (addC (C (p x)) a) := by
  classical
  obtain ⟨p,m⟩ := color_permute d
  refine ⟨p,fun x => ?_⟩
  have ne : neigh C A x = neigh C B (p x) := by
    funext a
    by_cases hit : ∃ y, C y = a
    · obtain ⟨y,rfl⟩ := hit
      have t := transfer C A x (C y)
      rw [no_neighbor _ s nz,m] at t
      have u := transfer C B (p x) (C y)
      rw [no_neighbor _ s nz] at u
      omega
    push_neg at hit
    simp [neigh,hit]
  refine ⟨ne,fun a => ?_⟩
  have t := transfer C A x a
  rw [m,ne] at t
  rw [ne]
  exact Nat.add_left_cancel (t.symm.trans (transfer C B (p x) a))

def Limited (C : W → Col V) : Prop :=
  ∀ a b c d : W, C a ≠ C b → C a ≠ C c → C a ≠ C d → C b ≠ C c →
   C b ≠ C d → C c ≠ C d → ∀ x, C x = C a ∨ C x = C b ∨ C x = C c ∨ C x = C d

omit [Fintype V] [DecidableEq W] in
theorem limited (n : Fintype.card W ≤ 5) (rep : ¬Function.Injective C) : Limited C := by
  intro a b c d ab ac ad bc bd cd x
  by_contra bad
  simp only [not_or] at bad
  obtain ⟨xa,xb,xc,xd⟩ := bad
  classical
  let U := Finset.univ.image C
  have small : U.card < Fintype.card W := by
    have t : U.card ≤ Fintype.card W := by simpa using (Finset.card_image_le
      (s:=Finset.univ) (f:=C))
    apply lt_of_le_of_ne t
    intro h
    have eq : (Finset.univ.image C).card = (Finset.univ : Finset W).card := by
      simpa using h
    have m := Finset.card_image_iff.mp eq
    exact rep (fun i j q => m (Finset.mem_univ i) (Finset.mem_univ j) q)
  have q : ({C x,C a,C b,C c,C d} : Finset (Col V)) ⊆ U := by
    simp [U,Finset.insert_subset_iff,Finset.mem_image]
  have l := Finset.card_le_card q
  simp [xa,xb,xc,xd,ab,ac,ad,bc,bd,cd] at l
  omega

noncomputable def links (C : W → Col V) (T : Graph W) (a b : Col V) :=
  ∑ x, if C x = a then neigh C T x b else 0

omit [DecidableEq W] in
theorem link_expand (a b : Col V) :
    links C A a b = ∑ x, ∑ y, if A x y = true ∧ C x = a ∧ C y = b then 1 else (0:ℕ) := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : C x = a <;> simp [h,neigh]

omit [DecidableEq W] in
theorem link_symm (g : Simple A) (a b : Col V) : links C A a b = links C A b a := by
  rw [link_expand,link_expand,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [g.symm y x,and_comm,and_left_comm,and_assoc]

omit [DecidableEq W] in
theorem totals
    (p : Equiv.Perm W) (m : ∀ x, neigh C A x = neigh C B (p x)) (a : Col V) :
    (∑ x, neigh C A x a) = ∑ x, neigh C B x a := by
  simp only [m]; exact Equiv.sum_comp p (fun x => neigh C B x a)

end LC.Split

/-! ## PMFour -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

noncomputable def made (C : W → Col V) (A : Graph W) (t : Col V) :=
  ∑ x, neigh C A x (addC (C x) t)

theorem link_total (C : W → Col V) (A : Graph W) (i : W) (a : Col V) :
    (if C i = a then neigh C A i a else 0) =
    if C i = a then neigh C A i (C i) else 0 := by
  split <;> simp_all

theorem anti (pr : Proper C A) (nz : ∀ x, N C x) (i : W) :
    neigh C A i (C i) = 0 := by
  classical
  have t (j) : ¬(A i j = true ∧ C j = C i) := by
    rintro ⟨e,l⟩
    rw [pr _ _ (nz i) l.symm] at e; contradiction
  simp [neigh,t]

structure Four (a b c d : Col V) (C : W → Col V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  tot : ∀ x, C x = a ∨ C x = b ∨ C x = c ∨ C x = d
  sum : addC a b = addC c d

variable {a b c d : Col V}


theorem Four.made_eq (h : Four a b c d C) (g : Simple A) :
    made C A (addC a b) = 2 * links C A a b + 2 * links C A c d := by
  rw [two_mul,two_mul]
  conv_rhs =>
    lhs; rhs; rw [link_symm g]
  conv_rhs =>
    rhs; rhs; rw [link_symm g]
  simp only [made,links,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases h.tot x with k|k|k|k
  · simp [k,h.ab,h.ac,h.ad]
  · simp [k,h.ab.symm,h.bc,h.bd]
  · simp [k,h.ac.symm,h.bc.symm,h.cd,h.sum]
  · simp [k,h.ad.symm,h.bd.symm,h.cd.symm,h.sum]

theorem Four.totals_eq (h : Four a b c d C) (A : Graph W) (t : Col V) :
    (∑ x, neigh C A x t) =
      links C A a t + links C A b t + links C A c t + links C A d t := by
  simp only [links,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases h.tot x with k|k|k|k
  · simp [k,h.ab,h.ac,h.ad]
  · simp [k,h.ab.symm,h.bc,h.bd]
  · simp [k,h.ac.symm,h.bc.symm,h.cd]
  · simp [k,h.ad.symm,h.bd.symm,h.cd.symm]

theorem links_diag (pr : Proper C A) (nz : ∀ x, N C x) (a : Col V) :
    links C A a a = 0 := by
  simp only [links,link_total,anti pr nz,ite_self,Finset.sum_const_zero]

theorem Four.force (h : Four a b c d C) (g : Simple A) (g' : Simple B)
    (nz : ∀ x, N C x) (pr : Proper C A) (pr' : Proper C B)
    (a1 : ∀ t, (∑ x, neigh C A x t) = ∑ x, neigh C B x t)
    (a2 : made C A (addC a b) = made C B (addC a b)) : links C A a b = links C B a b := by
  have t (i) := a1 i
  simp only [h.totals_eq] at t
  have x := t a
  have y := t b
  have u := t c
  have v := t d
  rw [h.made_eq g,h.made_eq g'] at a2
  simp only [links_diag pr nz,links_diag pr' nz,link_symm g b a,link_symm g' b a,
    link_symm g c a,link_symm g' c a,link_symm g d a,link_symm g' d a,
    link_symm g c b,link_symm g' c b,link_symm g d b,link_symm g' d b,
    link_symm g d c,link_symm g' d c] at x y u v
  omega
end LC.Split

/-! ## PMLinks -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

theorem isolated_sum {a b : Col V} (ne : a ≠ b) (g : Simple A)
    (no : ∀ u v, addC (C u) (C v) = addC a b → C u = a ∨ C u = b) :
    made C A (addC a b) = 2 * links C A a b := by
  classical
  rw [two_mul]
  conv_rhs => rhs; rw [link_symm g]
  simp only [made,links,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : C x = a
  · simp [h,ne]
  by_cases t : C x = b
  · simp [t,ne.symm]
  have q (v) : C v ≠ addC (C x) (addC a b) := by
    intro e
    exact (no x v (by rw [e,cancel])).elim h t
  simp [h,t,neigh,q]

theorem force_links [DecidableEq W] (s : Fresh C) (nz : ∀ x, N C x) (d : Residue R C z A B r)
    (g : Simple A) (g' : Simple B) (pr : Proper C A) (pr' : Proper C B)
    (k : Limited C) (x y : W) : links C A (C x) (C y) = links C B (C x) (C y) := by
  by_cases ne : C x = C y
  · rw [ne,links_diag pr nz,links_diag pr' nz]
  obtain ⟨p,t⟩ := neighbor_match s nz d
  have both (u : Col V) : made C A u = made C B u := by
    unfold made
    simp only [fun i => (t i).2 u]
    exact Equiv.sum_comp p (fun i => neigh C B i (addC (C i) u))
  by_cases no : ∀ u v, addC (C u) (C v) = addC (C x) (C y) → C u = C x ∨ C u = C y
  · have e := both (addC (C x) (C y))
    rw [isolated_sum ne g no, isolated_sum ne g' no] at e
    omega
  push_neg at no
  obtain ⟨u,v,f,xu,yu⟩ := no
  have xv : C x ≠ C v := by
    intro e; rw [←e,comm] at f; exact yu ((inj _) f)
  have yv : C y ≠ C v := by
    intro e; rw [←e,comm,comm (C x)] at f; exact xu ((inj _) f)
  have uv : C u ≠ C v := by
    intro e; rw [e,dup] at f; exact ne ((zero_sum _ _).mp f.symm)
  have four : Four (C x) (C y) (C u) (C v) C :=
    ⟨ne,Ne.symm xu,xv,Ne.symm yu,yv,uv,k _ _ _ _ ne (Ne.symm xu) xv (Ne.symm yu) yv uv,f.symm⟩
  exact four.force g g' nz pr pr' (totals p (fun x => (t x).1)) (both _)

def Lone (C : W → Col V) (u : W) := ∀ v, C v = C u → v = u
def AtMostOne (C : W → Col V) := ∀ x y, ¬Lone C x → ¬Lone C y → C x = C y

theorem link_single (A : Graph W) (y : W) {x : W} (q : Lone C x) :
    links C A (C x) (C y) = neigh C A x (C y) := by
  classical
  have e (v) : C v = C x ↔ v = x := ⟨q v,fun t => congrArg C t⟩
  simp [links,e]

theorem neigh_single (A : Graph W) (y : W) {x : W} (q : Lone C x) :
    neigh C A y (C x) = (A y x).toNat := by
  classical
  have e (v) : C v = C x ↔ v = x := ⟨q v,fun t => congrArg C t⟩
  unfold neigh
  rw [Finset.sum_eq_single x]
  · cases t : A y x <;> simp
  · intro j _ n
    simp [e,n]
  simp

theorem align_single [DecidableEq W] (s : Fresh C) (nz : ∀ x, N C x)
    (d : Residue R C z A B r) (g : Simple A) (g' : Simple B) (pr : Proper C A)
    (pr' : Proper C B) (k : Limited C) (o : AtMostOne C) : Ciso C C A B := by
  classical
  let L : W → Bool := fun x => decide (Lone C x)
  let f := fun (T : Graph W) (x : W) => neigh C T x
  have a (i) (e : L i = true) : f A i = f B i := by
    have q := of_decide_eq_true e
    funext v
    by_cases hit : ∃ y, C y = v
    · obtain ⟨y,rfl⟩ := hit
      simpa only [f,link_single A y q,link_single B y q] using force_links s nz d g g' pr pr' k i y
    push_neg at hit
    simp [f,neigh,hit]
  obtain ⟨p,u⟩ := neighbor_match s nz d
  have b (F : (Col V → ℕ) → ℕ) : (∑ i, F (f A i)) = ∑ i, F (f B i) := by
    simp only [f,fun x => (u x).1]
    exact Equiv.sum_comp p (fun x => F (neigh C B x))
  obtain ⟨q,t⟩ := perm_stat _ _ (tag_sum (f A) (f B) L b a)
  have fix (x) (l : Lone C x) : q x = x := by
    have w := t x
    simp only [L,decide_eq_true_eq,if_pos l] at w
    split at w
    · exact (Sum.inl.inj w).symm
    contradiction
  have keep (x) : Lone C (q x) ↔ Lone C x := by
    constructor
    · intro h
      exact (q.injective (fix _ h)) ▸ h
    intro h
    rwa [fix x h]
  have colors (x) : C x = C (q x) := by
    by_cases m : Lone C x
    · rw [fix _ m]
    exact o _ _ m (fun v => m ((keep _).mp v))
  have eq (x) : neigh C A x = neigh C B (q x) := by
    by_cases m : Lone C x
    · rw [fix _ m]
      exact a x (by simpa [L])
    have w := t x
    simp only [L,decide_eq_true_eq,keep,m,if_false] at w
    exact Sum.inr.inj w
  have at_one (x y) (m : Lone C y) : A x y = B (q x) (q y) := by
    rw [fix y m]
    have w := congrFun (eq x) (C y)
    rw [neigh_single _ _ m,neigh_single _ _ m] at w
    have inj : Function.Injective Bool.toNat := by
      rintro (_|_) (_|_) h <;> first | rfl | contradiction
    exact inj w
  refine ⟨q,colors,?_⟩
  intro x y
  by_cases hy : Lone C y
  · exact at_one x y hy
  by_cases hx : Lone C x
  · rw [g.symm,g'.symm]; exact at_one y x hx
  have w := o x y hx hy
  rw [pr _ _ (nz x) w,pr' _ _ (nz _) (by rw [← colors,← colors,w])]

end LC.Split

/-! ## LMCenter -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W} {x y : W}

def Proper (C : W → V → Bool) (A : Graph W) :=
  ∀ x y, C x = C y → A x y = false
def OnLine (C : W → V → Bool) :=
  ∀ x y, C x ≠ C y → ∀ w, C w = C x ∨ C w = C y ∨ C w = addC (C x) (C y)

theorem OnLine.post (q : OnLine C) (p : Proper C A) (ne : C x ≠ C y) (u w : W) :
    pivotColors C A u w = C x ∨ pivotColors C A u w = C y ∨
      pivotColors C A u w = addC (C x) (C y) := by
  cases e : A u w
  · simpa [pivotColors,e] using q x y ne w
  have m : C u ≠ C w := by intro f; rw [p u w f] at e; contradiction
  simp only [pivotColors,e,if_true]
  rcases q x y ne u with i|i|i <;> rcases q x y ne w with j|j|j <;>
    rw [i,j] at m ⊢ <;> first | exact (m rfl).elim | simp [comm (C y) (C x),assoc]

variable [Fintype W] [Fintype V]
theorem center_fixed (p : Proper C A) (n : ∀ x, C x ≠ nullC) (x : W) :
    freq (pivotColors C A x) (C x) = freq C (C x) := by
  classical
  unfold freq
  apply Finset.sum_congr rfl
  intro w _
  cases f : A x w
  · simp [pivotColors,f]
  have m : C w ≠ C x := by intro q; rw [p x w q.symm] at f; contradiction
  have h : addC (C x) (C w) ≠ C x := by
    intro e
    exact n w (inj _ (e.trans (zz _).symm))
  simp [pivotColors,f,h,m]

theorem OnLine.rigid (q : OnLine C) (p : Proper C A) (p' : Proper C B)
    (n : ∀ x, C x ≠ nullC)
    (e : freq (pivotColors C A x) = freq (pivotColors C B y))
    (ne : C x ≠ C y) : freq (pivotColors C A x) = freq C := by
  have h0 := center_fixed p n x
  have h1 : freq (pivotColors C A x) (C y) = freq C (C y) := by
    rw [e,center_fixed p' n y]
  have h2 : freq (pivotColors C A x) (addC (C x) (C y)) =
      freq C (addC (C x) (C y)) := by
    have t := ZM.shift C A x (C y)
    unfold delta cnt at t
    omega
  funext u
  by_cases bad : u = C x ∨ u = C y ∨ u = addC (C x) (C y)
  · rcases bad with rfl|rfl|rfl
    · exact h0
    · exact h1
    exact h2
  have none (i : W) : C i ≠ u := fun e => bad (e ▸ q x y ne i)
  have none' (i : W) : pivotColors C A x i ≠ u := fun e => bad (e ▸ q.post p ne x i)
  classical
  simp [freq,none,none']

variable [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

theorem match_frequencies (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    ∃ p : Equiv.Perm W, ∀ x, freq (pivotColors C A x) = freq (pivotColors C B (p x)) := by
  classical
  apply perm_stat (fun x => freq (pivotColors C A x)) (fun x => freq (pivotColors C B x))
  intro f
  have obs : Obs (fun (c : W → V → Bool) (_ : Graph W) => f (freq c)) := by
    rintro c d X Y ⟨p,e,_⟩
    apply congrArg f
    funext v
    simp only [freq,e]
    exact Equiv.sum_comp p (fun i => if d i = v then 1 else 0)
  exact Nat.add_left_cancel (t _ obs)

theorem OnLine.match_centers (q : OnLine C) (p : Proper C A) (p' : Proper C B)
    (n : ∀ x, C x ≠ nullC)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    ∃ f : Equiv.Perm W, (∀ x, C x = C (f x)) ∧
      ∀ x, freq (pivotColors C A x) = freq (pivotColors C B (f x)) := by
  obtain ⟨u,m⟩ := match_frequencies t
  let a := fun x => (C x, freq (pivotColors C A x))
  let b := fun x => (C x, freq (pivotColors C B x))
  have stat (F : (Col V × (Col V → ℕ)) → ℕ) : (∑ x, F (a x)) = ∑ x, F (b x) := by
    let base := fun x => F (C x, freq C)
    have diff (x : W) : F (a x) + base (u x) = F (b (u x)) + base x := by
      by_cases h : C x = C (u x)
      · simp [a,b,base,m x,h]
      have r := q.rigid p p' n (m x) h
      simp only [a,b,base,←m x,r,Nat.add_comm]
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => diff x)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp u base,
      Equiv.sum_comp u (fun x => F (b x))] at s
    exact Nat.add_right_cancel s
  obtain ⟨f,e⟩ := perm_stat a b stat
  exact ⟨f,fun x => congrArg Prod.fst (e x),fun x => congrArg Prod.snd (e x)⟩

def pull (p : Equiv.Perm W) (T : Graph W) : Graph W := fun x y => T (p x) (p y)
omit [Fintype W] [Fintype V] [DecidableEq W] in
theorem pull_simple (g : Simple A) (p : Equiv.Perm W) : Simple (pull p A) :=
  ⟨fun _ => g.diag _,fun _ _ => g.symm _ _⟩

omit [Fintype W] [Fintype V] [DecidableEq W] in
theorem pull_proper (g : Proper C A) (p : Equiv.Perm W) (e : ∀ x, C x = C (p x)) :
    Proper C (pull p A) := fun i j m =>
  g _ _ ((e i).symm.trans (m.trans (e j)))

omit [DecidableEq W] in
theorem pull_color (C : W → V → Bool) (A : Graph W) (p : Equiv.Perm W)
    (e : ∀ x, C x = C (p x)) (x : W) :
    freq (pivotColors C (pull p A) x) = freq (pivotColors C A (p x)) := by
  classical
  funext c
  have t (y : W) : pivotColors C (pull p A) x y = pivotColors C A (p x) (p y) := by
    unfold pivotColors pull
    rw [←e x,←e y]
  simp only [freq,t]
  exact Equiv.sum_comp p (fun y => if pivotColors C A (p x) y = c then 1 else 0)

theorem pull_score (C : W → V → Bool) (A : Graph W) (p : Equiv.Perm W)
    (e : ∀ x, C x = C (p x)) {F} (o : Obs F) :
    Score R C Z (pull p A) F = Score R C Z A F := by
  unfold Score
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply o
    refine ⟨p,?_,?_⟩
    · intro x; unfold actColor; rw [←e x]
    intro x y
    simp [flip,pull,←e x,←e y,p.injective.eq_iff]
  rw [←Equiv.sum_comp p (fun x => F (pivotColors C A x) (lc A x))]
  apply Finset.sum_congr rfl
  intro x _
  apply o
  refine ⟨p,?_,?_⟩
  · intro y; unfold pivotColors pull; rw [←e x,←e y]
  intro y z; simp [lc,pull,p.injective.eq_iff]

end LC.LM

/-! ## LMFan -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}


structure Fan (C : W → V → Bool) (a b : W) (α : V → Bool) : Prop where
  ab : a ≠ b
  relation : addC (C a) (C b) = α
  other : ∀ x, x ≠ a → x ≠ b → C x = α
  nz : ∀ x, C x ≠ nullC
  a_only : ∀ x, C x = C a → x = a
  b_only : ∀ x, C x = C b → x = b

theorem Fan.distinct (f : Fan C a b α) :
    C a ≠ C b ∧ C a ≠ α ∧ C b ≠ α := by
  refine ⟨fun e => f.ab (f.b_only _ e),?_,?_⟩
  · intro eq
    have t := f.relation.trans eq.symm
    exact f.nz _ (inj _ (t.trans (zz _).symm))
  intro eq
  have t := f.relation.trans eq.symm
  rw [comm] at t
  exact f.nz _ (inj _ (t.trans (zz _).symm))

def Three (C : W → V → Bool) (α β γ : V → Bool) :=
  ∀ x, C x = α ∨ C x = β ∨ C x = γ

theorem three_on (q : Three C α β γ) (r : addC α β = γ) : OnLine C := by
  intro x y ne z
  have ab : addC β α = γ := (comm _ _).trans r
  have ac : addC α γ = β := by rw [←r,cancel]
  have ca : addC γ α = β := (comm _ _).trans ac
  have bc : addC β γ = α := by rw [←r,cancel']
  have cb : addC γ β = α := (comm _ _).trans bc
  have h := q z
  rcases q x with i|i|i <;> rcases q y with j|j|j <;> rw [i,j] at ne ⊢ <;>
    first | contradiction | (rw [r]; tauto) | (rw [ab]; tauto) | (rw [ac]; tauto) |
          (rw [ca]; tauto) | (rw [bc]; tauto) | (rw [cb]; tauto)

theorem Fan.line (f : Fan C a b α) : OnLine C := by
  apply three_on _ f.relation
  intro w
  by_cases wa : w = a
  · exact .inl (congrArg C wa)
  by_cases wb : w = b
  · exact .inr (.inl (congrArg C wb))
  exact .inr (.inr (f.other _ wa wb))

variable [Fintype V] [Fintype W]

noncomputable def nb (C : W → V → Bool) (A : Graph W) (u : W) (α : V → Bool) : ℕ := by
  classical
  exact ∑ x, if C x = α then (A u x).toNat else 0

theorem transfer (C : W → V → Bool) (A : Graph W) (u : W) (α : V → Bool) :
    freq (pivotColors C A u) α + nb C A u α =
    freq C α + nb C A u (addC (C u) α) := by
  classical
  simp only [freq,nb,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have eq : addC (C u) (C x) = α ↔ C x = addC (C u) α := by
    rw [←(inj (C u)).eq_iff (a:=C x) (b:=addC (C u) α),cancel]
  cases e : A u x <;> simp [pivotColors,e,eq,Nat.add_comm]

def AlignedRows (C : W → V → Bool) (A B : Graph W) :=
  ∀ x, freq (pivotColors C A x) = freq (pivotColors C B x)

theorem AlignedRows.balance (p : AlignedRows C A B) (x : W) (α : V → Bool) :
    nb C A x α + nb C B x (addC (C x) α) =
    nb C B x α + nb C A x (addC (C x) α) := by
  have ha := transfer C A x α
  have hb := transfer C B x α
  rw [p x] at ha
  omega

theorem nb_single (f : ∀ x, C x = C a → x = a) (A : Graph W) (u : W) :
    nb C A u (C a) = (A u a).toNat := by
  classical
  have iff' (x : W) : C x = C a ↔ x = a := ⟨f _,congrArg C⟩
  simp [nb,iff']

theorem Fan.rows (f : Fan C a b α) (p : AlignedRows C A B)
    (u : W) (ua : u ≠ a) (ub : u ≠ b) :
    (A u a).toNat + (B u b).toNat = (B u a).toNat + (A u b).toNat := by
  have t := p.balance u (C a)
  have l : addC (C u) (C a) = C b := by rw [f.other u ua ub,←f.relation,comm,cancel]
  simpa only [l,nb_single f.a_only,nb_single f.b_only] using t

theorem Fan.degree (f : Fan C a b α) (g : Simple A) :
    deg A a = nb C A a α + (A a b).toNat := by
  classical
  have split (u : W) : (A a u).toNat =
      (if C u = α then (A a u).toNat else 0) + if u = b then (A a b).toNat else 0 := by
    by_cases ua : u = a
    · subst u; simp [g.diag,f.ab]
    by_cases ub : u = b
    · subst u; simp [f.distinct.2.2]
    simp [f.other u ua ub,ub]
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun u _ => split u)
  simpa [Finset.sum_add_distrib,nb,deg,wt] using q

theorem Fan.total (f : Fan C a b α) (g : Simple A) (g' : Simple B) (p : AlignedRows C A B) :
    deg A a + 2 * (B a b).toNat = deg B a + 2 * (A a b).toNat := by
  have t := p.balance a (C b)
  rw [f.relation,nb_single f.b_only,nb_single f.b_only] at t
  rw [f.degree g,f.degree g']
  omega

end LC.LM

/-! ## LMFanPerm -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

def PairRows (a b : W) (A B : Graph W) :=
  ∀ x, x ≠ a → x ≠ b →
    (A x a).toNat + (B x b).toNat = (B x a).toNat + (A x b).toNat

theorem pair_same {x y z t : Bool} (e : x.toNat + t.toNat = z.toNat + y.toNat)
    (h : x = z) : y = t := by
  rw [h] at e
  have tt := Nat.add_left_cancel e
  cases y <;> cases t <;> simp at tt ⊢

theorem pair_up {x y z t : Bool} (e : x.toNat + t.toNat = z.toNat + y.toNat)
    (h : x = false) (k : z = true) : y = false ∧ t = true := by
  have lim (v : Bool) : v.toNat ≤ 1 := by cases v <;> simp
  have a := lim t
  have b := lim y
  rw [h,k] at e
  simp only [Bool.toNat_true,Bool.toNat_false] at e
  have a0 : y.toNat = 0 := by omega
  have b1 : t.toNat = 1 := by omega
  constructor
  · cases y <;> simp at a0 ⊢
  cases t <;> simp at b1 ⊢

theorem Fan.canonical (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B)
    (q : Equiv.Perm W) (e : ∀ x, C x = C (q x))
    (m : ∀ x, A x a = B (q x) a) (n : ∀ x, A x b = B (q x) b) :
    Ciso C C A B := by
  have qa : q a = a := f.a_only _ (e a).symm
  have qb : q b = b := f.b_only _ (e b).symm
  refine ⟨q,e,?_⟩
  intro x y
  by_cases xa : x = a
  · subst x; rw [qa,g.symm a y,g'.symm a (q y),m]
  by_cases xb : x = b
  · subst x; rw [qb,g.symm b y,g'.symm b (q y),n]
  by_cases ya : y = a
  · subst y; rw [qa,m]
  by_cases yb : y = b
  · subst y; rw [qb,n]
  have l := (f.other _ xa xb).trans (f.other _ ya yb).symm
  rw [p x y l,p' (q x) (q y) ((e x).symm.trans (l.trans (e y)))]

variable [Fintype W]
theorem Fan.match_rows (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B)
    (eq : A a b = B a b) (m : PairRows a b A B) (n : deg A a = deg B a) :
    Ciso C C A B := by
  let fA := fun x => (C x,A x a,A x b)
  let fB := fun x => (C x,B x a,B x b)
  have stat (F : Col V × Bool × Bool → ℕ) :
      (∑ x, F (fA x)) = ∑ x, F (fB x) := by
    let l := F (α,true,true)
    let r := F (α,false,false)
    have k (x : W) : F (fA x) + l * (B a x).toNat + r * (A a x).toNat =
        F (fB x) + l * (A a x).toNat + r * (B a x).toNat := by
      by_cases xa : x = a
      · subst x; simp [fA,fB,g.diag,g'.diag,eq]
      by_cases xb : x = b
      · subst x; simp [fA,fB,g.diag,g'.diag,g.symm b a,g'.symm b a,eq]
      rw [g.symm a x,g'.symm a x]
      have h := m x xa xb
      by_cases e : A x a = B x a
      · simp [fA,fB,e,pair_same h e]
      have cases' : A x a = false ∧ B x a = true ∨ A x a = true ∧ B x a = false := by
        generalize A x a = u, B x a = v at e ⊢
        cases u <;> cases v <;> simp at e ⊢
      rcases cases' with ⟨j,k⟩|⟨j,k⟩
      · obtain ⟨i,v⟩ := pair_up h j k
        simp only [fA,fB,f.other _ xa xb,j,k,i,v,Bool.toNat_false,Bool.toNat_true,
          Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,l,r,Nat.add_comm]
      obtain ⟨i,v⟩ := pair_up h.symm k j
      simp only [fA,fB,f.other _ xa xb,j,k,i,v,Bool.toNat_false,Bool.toNat_true,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,l,r,Nat.add_comm]
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => k x)
    unfold deg wt at n
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,n] at s
    omega
  obtain ⟨q,w⟩ := perm_stat fA fB stat
  exact f.canonical g g' p p' q (fun x => congrArg Prod.fst (w x))
    (fun x => congrArg (fun u => u.2.1) (w x)) (fun x => congrArg (fun u => u.2.2) (w x))

end LC.LM

/-! ## LMFanEnd -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

variable [Fintype W] [DecidableEq W] [Fintype V] {R : V → Bool} {Z : V → V → Bool}
theorem Fan.find (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (e : AlignedRows C A B) (ab : A a b = false) (bb : B a b = true) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ A x a = false ∧ A x b = false ∧ B x a = true ∧ B x b = true := by
  by_contra bad
  have le (x : W) : (B a x).toNat ≤ (A a x).toNat + (if x = b then 1 else 0) := by
    by_cases xa : x = a
    · subst x; simp [g.diag,g'.diag]
    by_cases xb : x = b
    · subst x; simp [ab,bb]
    rw [g.symm a x,g'.symm a x,if_neg xb,Nat.add_zero]
    cases j : A x a
    · cases k : B x a
      · exact Nat.le_refl _
      obtain ⟨p,q⟩ := pair_up (f.rows e x xa xb) j k
      exact False.elim (bad ⟨x,xa,xb,j,p,k,q⟩)
    cases B x a <;> simp
  have L := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => le x)
  have H := f.total g g' e
  unfold deg wt at H
  simp only [ab,bb,Bool.toNat_true,Bool.toNat_false] at H
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at L
  omega

theorem score_iso (q : Ciso C C A B) (F) (o : Obs F) :
    Score R C Z A F = Score R C Z B F := by
  obtain ⟨p,e,f⟩ := q
  have h : A = pull p B := funext (fun x => funext (f x))
  rw [h,pull_score C B p e o]

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem pull_fan {A' : Graph W}
    (q : Ciso C C A A') (r : Ciso C C A' B) : Ciso C C A B := by
  obtain ⟨p,hp,ep⟩ := q
  obtain ⟨u,hu,eu⟩ := r
  exact ⟨p.trans u,fun x => (hp x).trans (hu _),fun x y => (ep x y).trans (eu _ _)⟩

theorem Fan.no_gain (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (e : AlignedRows C A B)
    (m : Fintype.card W ≤ 5)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (ab : A a b = false) (bb : B a b = true) : False := by
  obtain ⟨x,xa,xb,ha,hb,ka,kb⟩ := f.find g g' e ab bb
  let s := support3 a b x
  have q : Circuit C s a b x :=
    ⟨f.ab,xa.symm,xb.symm,by simp [s,support3],f.relation.trans (f.other _ xa xb).symm⟩
  let D : Graph W := fun i j => A i j || (s i && s j && decide (i ≠ j))
  have dg : Simple D := by
    constructor
    · intro i; simp [D,g.diag]
    intro i j
    by_cases l : i = j
    · subst j; rfl
    simp [D,g.symm i j,l,Ne.symm l,Bool.and_comm]
  have dp : Proper C D := by
    intro i j k
    have h : ¬ (s i = true ∧ s j = true ∧ i ≠ j) := by
      rintro ⟨si,sj,ij⟩
      rcases (q.support i).mp si with u|u|u <;> subst i <;>
        rcases (q.support j).mp sj with v|v|v <;> subst j <;>
        first | contradiction | exact ij (f.a_only _ k) | exact ij (f.b_only _ k) |
          exact ij (f.a_only _ k.symm).symm | exact ij (f.b_only _ k.symm).symm
    simp [D,p i j k]
    exact fun si sj => Classical.byContradiction (fun ne => h ⟨si,sj,ne⟩)
  have d3 : Mono3 D a b x true := by simp [Mono3,D,s,support3,f.ab,xa.symm,xb.symm]
  have i3 : Mono3 A a b x false :=
    ⟨ab,(g.symm _ _).trans ha,(g.symm _ _).trans hb⟩
  have fill : Pure.Fill A D s := by
    apply q.fill g dg i3 d3
    intro u v h
    rcases h with f|f <;> simp [D,f]
  have dr : PairRows a b D B := by
    intro y ya yb
    by_cases hy : y = x
    · subst y
      rw [dg.symm x a,dg.symm x b,d3.2.1,d3.2.2,ka,kb]
    have sy : s y = false := by simp [s,support3,ya,yb,hy]
    simpa [D,sy] using f.rows e y ya yb
  have dd : deg D a = deg B a := by
    have l := fill.degree a
    have sa : s a = true := by simp [s,support3]
    rw [sa] at l
    have eq := f.total g g' e
    simp only [ab,bb,Bool.toNat_true,Bool.toNat_false] at l eq
    omega
  have iso := f.match_rows dg g' dp p' (d3.1.trans bb.symm) dr dd
  apply triangle_impossible (R:=R) (Z:=Z) m fill q f.nz p
  intro F o
  rw [t F o,score_iso (R:=R) (Z:=Z) iso F o]

theorem Fan.aligned (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (e : AlignedRows C A B)
    (m : Fintype.card W ≤ 5)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  by_cases eq : A a b = B a b
  · have tt := f.total g g' e
    rw [eq] at tt
    exact f.match_rows g g' p p' eq (f.rows e) (Nat.add_right_cancel tt)
  cases u : A a b <;> cases v : B a b <;> rw [u,v] at eq
  · contradiction
  · exact (f.no_gain g g' p p' e m t u v).elim
  · exact (f.no_gain (R:=R) (Z:=Z) g' g p' p (fun i => (e i).symm) m
      (fun F o => (t F o).symm) v u).elim
  contradiction

theorem Fan.complete (f : Fan C a b α) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (m : Fintype.card W ≤ 5)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  obtain ⟨u,e,h⟩ := f.line.match_centers p p' f.nz t
  have row : AlignedRows C A (pull u B) := fun x => (h x).trans (pull_color C B u e x).symm
  have t' : ∀ F, Obs F → Score R C Z A F = Score R C Z (pull u B) F := by
    intro F o
    rw [t F o,pull_score C B u e o]
  have iso := f.aligned g (pull_simple g' u) p (pull_proper p' u e) row m t'
  exact pull_fan iso ⟨u,e,fun _ _ => rfl⟩

end LC.LM

/-! ## LMGrid -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure
structure Grid (C : W → V → Bool) (a b c d e : W) : Prop extends Five a b c d e where
  aa : C a ≠ C b
  ad' : C a ≠ C d
  bd' : C b ≠ C d
  row : C b = C c
  col : C d = C e
  link : addC (C b) (C d) = C a
  nz : ∀ u, C u ≠ nullC

structure Rect (A : Graph W) (b c d e : W) : Prop extends Simple A where
  bc0 : A b c = false
  de0 : A d e = false

theorem Grid.rot (h : Grid C a b c d e) : Grid C a d e b c :=
  ⟨h.toFive.rot,h.ad',h.aa,h.bd'.symm,h.col,h.row,(comm _ _).trans h.link,h.nz⟩

theorem Rect.rot (p : Rect A b c d e) : Rect A d e b c :=
  ⟨p.toSimple,p.de0,p.bc0⟩

theorem Grid.geom (h : Grid C a b c d e) (p : Proper C A) (g : Simple A) :
    Rect A b c d e := ⟨g,p _ _ h.row,p _ _ h.col⟩

theorem Grid.line (h : Grid C a b c d e) : OnLine C := by
  apply three_on _ h.link
  intro x
  rcases h.all x with i|i|i|i|i <;> subst x <;> simp [h.row,h.col]

theorem Grid.single (h : Grid C a b c d e) (x : W) (q : C x = C a) : x = a := by
  rcases h.all x with i|i|i|i|i <;> subst x
  · rfl
  · exact (h.aa q.symm).elim
  · exact (h.aa (q.symm.trans h.row.symm)).elim
  · exact (h.ad' q.symm).elim
  exact (h.ad' (q.symm.trans h.col.symm)).elim

theorem Grid.row_iff (h : Grid C a b c d e) (x : W) :
    C x = C b ↔ x = b ∨ x = c := by
  constructor
  · intro i
    rcases h.all x with j|j|j|j|j <;> subst x
    · exact (h.aa i).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact (h.bd' i.symm).elim
    exact (h.bd' (i.symm.trans h.col.symm)).elim
  rintro (xx|xx) <;> subst x
  · rfl
  exact h.row.symm

def fl (A : Graph W) (a b c : W) := (A a b).toNat + (A a c).toNat
def cells (A : Graph W) (b c d e : W) := fl A b d e + fl A c d e
def rowtri (A : Graph W) (a b d e : W) :=
  (A a b).toNat * ((A b d).toNat * (A a d).toNat + (A b e).toNat * (A a e).toNat)
def blocks (A : Graph W) (a b c d e : W) :=
  rowtri A a b d e + rowtri A a c d e

theorem cells_rot (g : Simple A) : cells A d e b c = cells A b c d e := by
  unfold cells fl
  rw [g.symm d b,g.symm e b,g.symm d c,g.symm e c]
  omega

variable [Fintype W]
theorem Five.size (h : Five a b c d e) : Fintype.card W = 5 := by
  simpa using h.sum (fun _ => 1)

theorem Five.degree_a (h : Five a b c d e) (g : Simple A) :
    deg A a = fl A a b c + fl A a d e := by
  simp [deg,wt,h.sum,g.diag,fl,Nat.add_assoc]

theorem Five.degree_b (h : Five a b c d e) (g : Rect A b c d e) :
    deg A b = (A a b).toNat + fl A b d e := by
  simp [deg,wt,h.sum,g.diag,g.bc0,g.symm b a,fl,Nat.add_assoc]

theorem Five.degree_c (h : Five a b c d e) (g : Rect A b c d e) :
    deg A c = (A a c).toNat + fl A c d e := by
  simp [deg,wt,h.sum,g.diag,g.bc0,g.symm c b,g.symm c a,fl,Nat.add_assoc]

theorem Five.total_mass (h : Five a b c d e) (g : Rect A b c d e) :
    mass A = 2 * (fl A a b c + fl A a d e + cells A b c d e) := by
  rw [mass,h.sum,h.degree_a g.toSimple,h.degree_b g,h.degree_c g,
    h.rot.degree_b g.rot,h.rot.degree_c g.rot]
  have k := cells_rot (b:=b) (c:=c) (d:=d) (e:=e) g.toSimple
  unfold cells fl at k ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem Five.cycles (h : Five a b c d e) (g : Rect A b c d e) :
    Pure.cycles A = 6 * blocks A a b c d e := by
  simp only [Pure.cycles,inside,h.sum,g.diag,
    g.symm b a,g.symm c a,g.symm d a,g.symm e a,g.symm c b,g.symm d b,g.symm e b,g.symm d c,g.symm e c,g.symm e d,
    g.bc0,g.de0,Bool.false_and,Bool.and_false,bit_mul,Bool.toNat_false,
    Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,blocks,rowtri]
  ring

theorem Grid.fixed_inside (h : Grid C a b c d e) (g : Rect A b c d e) (i : V) :
    inside A (fun x => C x i) = 2 * (
      (C a i).toNat * (C b i).toNat * fl A a b c +
      (C a i).toNat * (C d i).toNat * fl A a d e +
      (C b i).toNat * (C d i).toNat * cells A b c d e) := by
  simp only [inside,h.toFive.sum,g.diag,
    g.symm b a,g.symm c a,g.symm d a,g.symm e a,g.symm c b,g.symm d b,g.symm e b,g.symm d c,g.symm e c,g.symm e d,
    g.bc0,g.de0,Bool.false_and,Bool.and_false,bit_mul,Bool.toNat_false,
    Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,←h.row,←h.col,cells,fl]
  ring

variable [Fintype V]
theorem Grid.nb_col (h : Grid C a b c d e) (A : Graph W) (x : W) :
    nb C A x (C d) = fl A x d e := by
  classical
  have t (y : W) := h.rot.row_iff y
  simp [nb,h.toFive.sum,t,h.ad,h.ae,h.bd,h.be,h.cd,h.ce,fl]

def Side (A B : Graph W) (a b c d e : W) :=
  (fl A b d e + (B a b).toNat = fl B b d e + (A a b).toNat) ∧
  (fl A c d e + (B a c).toNat = fl B c d e + (A a c).toNat)

theorem Grid.side (h : Grid C a b c d e) (g : Simple A) (g' : Simple B)
    (m : AlignedRows C A B) : Side A B a b c d e := by
  constructor
  · have t := m.balance b (C d)
    rw [h.link,h.nb_col,h.nb_col,nb_single h.single,nb_single h.single,g.symm b a,g'.symm b a] at t
    exact t
  have t := m.balance c (C d)
  rw [←h.row,h.link,h.nb_col,h.nb_col,nb_single h.single,nb_single h.single,g.symm c a,g'.symm c a] at t
  exact t

end LC.LM

/-! ## PMSwitch -/
namespace LC.Split
open ZM Pure
variable {W V : Type} [Fintype W] [Fintype V] {A B : Graph W} {C : W → Col V}

theorem project_neigh [DecidableEq V] (C : W → Col V) (A : Graph W) (x : W) (f : Col V → ℕ) :
    (∑ b, neigh C A x b * f b) = ∑ y, (A x y).toNat * f (C y) := by
  classical
  simp only [neigh,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  cases e : A x y <;> simp [e,ite_mul]

theorem deg_pro (d : ∀ x, neigh C A x = neigh C B x) (x : W) : deg A x = deg B x := by
  classical
  have t := project_neigh C A x (fun _ => 1)
  rw [d,project_neigh] at t
  simpa only [deg,wt,mul_one] using t.symm

theorem cycles_pro [DecidableEq W] (d : ∀ x, neigh C A x = neigh C B x)
    (g : Simple A) (h : Simple B) (m : ordinary A = ordinary B) :
    cycles A = cycles B := by
  have s := ordinary_count g
  simp only [m,mass,forks,deg_pro d] at s
  have t := ordinary_count h
  unfold mass forks at t
  omega

theorem opposite {x y : W} (d : neigh C A x = neigh C B x)
    (e : A x y = true) (f : B x y = false) :
    ∃ z, C z = C y ∧ A x z = false ∧ B x z = true := by
  classical
  by_contra bad
  have t : neigh C B x (C y) < neigh C A x (C y) := by
    unfold neigh
    apply Finset.sum_lt_sum
    · intro v _
      by_cases q : B x v = true ∧ C v = C y
      · have u : A x v = true := by
          cases r : A x v
          · exact (bad ⟨_,q.2,r,q.1⟩).elim
          rfl
        simp [u,q.1,q.2]
      simp [q]
    exact ⟨y,Finset.mem_univ _,by simp [e,f]⟩
  rw [d] at t
  exact Nat.lt_irrefl _ t

structure Switch (C : W → Col V) (A B : Graph W) (b c d e : W) : Prop where
  left : C b = C c
  right : C d = C e
  apart : C b ≠ C d
  bc : b ≠ c
  de : d ≠ e
  bd : A b d = true
  bd' : B b d = false
  be : A b e = false
  be' : B b e = true
  cd : A c d = false
  cd' : B c d = true
  ce : A c e = true
  ce' : B c e = false

variable {a b c d e : W} [DecidableEq W]

theorem make_switch (k : Fintype.card W ≤ 5) (g : Simple A) (h : Simple B)
    (pr : Proper C A) (nz : ∀ x, N C x)
    (p : ∀ x, neigh C A x = neigh C B x) (bd : A b d = true) (bd' : B b d = false) :
    ∃ c e, Switch C A B b c d e := by
  obtain ⟨e,r,be,be'⟩ := opposite (p b) bd bd'
  obtain ⟨c,l,cd,cd'⟩ := opposite (p d) ((g.symm _ _).trans bd) ((h.symm _ _).trans bd')
  rw [g.symm] at cd
  rw [h.symm] at cd'
  have ne : C b ≠ C d := by intro q; rw [pr b d (nz _) q] at bd; contradiction
  have bc : b ≠ c := by intro q; rw [←q,bd] at cd; contradiction
  have de : d ≠ e := by intro q; rw [←q,bd] at be; contradiction
  suffices E : A c e = true ∧ B c e = false from
    ⟨c,e,l.symm,r.symm,ne,bc,de,bd,bd',be,be',cd,cd',E.1,E.2⟩
  obtain ⟨u,hu,au,bu⟩ := opposite (p c).symm cd' cd
  obtain ⟨v,hv,av,bv⟩ := opposite (p e).symm ((h.symm _ _).trans be') ((g.symm _ _).trans be)
  by_cases eq : u = e
  · subst u; exact ⟨bu,au⟩
  by_cases eq' : v = c
  · subst v; exact ⟨(g.symm _ _).trans bv,(h.symm _ _).trans av⟩
  have ud : u ≠ d := by intro q; rw [q,cd] at bu; contradiction
  have vb : v ≠ b := by intro q; rw [q,h.symm,be'] at av; contradiction
  have q := Finset.card_le_univ ({b,c,v,d,e,u} : Finset W)
  have n (i j : W) (li : C i = C b) (rj : C j = C d) : i ≠ j :=
    fun t => ne (li.symm.trans ((congrArg C t).trans rj))
  simp [bc,vb.symm,Ne.symm eq',de,ud.symm,Ne.symm eq,n b d rfl rfl,n b e rfl r,n b u rfl hu,
    n c d l rfl,n c e l r,n c u l hu,n v d hv rfl,n v e hv r,n v u hv hu] at q
  omega

end LC.Split

/-! ## PMAlign -/
namespace LC.Split
open ZM Pure
variable {W V : Type} {A B : Graph W} {C : W → Col V} {a b c d e : W}

namespace Switch
variable (l : Switch C A B b c d e)
include l
theorem transpose (g : Simple A) (h : Simple B) : Switch C A B d e b c :=
  ⟨l.right,l.left,l.apart.symm,l.de,l.bc,
    (g.symm _ _).trans l.bd,(h.symm _ _).trans l.bd',
    (g.symm _ _).trans l.cd,(h.symm _ _).trans l.cd',
    (g.symm _ _).trans l.be,(h.symm _ _).trans l.be',
    (g.symm _ _).trans l.ce,(h.symm _ _).trans l.ce'⟩

theorem sep : b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e :=
  ⟨ne_of_apply_ne C l.apart, ne_of_apply_ne C (by rw [←l.right];exact l.apart),
    ne_of_apply_ne C (by rw [←l.left];exact l.apart),
    ne_of_apply_ne C (by rw [←l.left,←l.right];exact l.apart)⟩

theorem rect (g : Simple A) (pr : Proper C A) (nz : ∀ x, N C x) :
    LM.Rect A b c d e := ⟨g,pr _ _ (nz _) l.left,pr _ _ (nz _) l.right⟩

variable [Fintype W] [DecidableEq W]

omit [Fintype W] in
theorem flip_left (g : Simple A) (h : Simple B)
    (pr : Proper C A) (ps : Proper C B) (nz : ∀ x, N C x)
    (ext : ∀ x, x ≠ b → x ≠ c → x ≠ d → x ≠ e →
      A x b = A x c ∧ ∀ i, A x i = B x i) :
    Ciso C C A B := by
  let p := Equiv.swap b c
  have ab := pr _ _ (nz _) l.left
  have hb := ps _ _ (nz _) l.left
  have step (x) : A b x = B c (p x) ∧ A c x = B b (p x) := by
    by_cases i : x = b
    · subst x; simp [p,g.diag,h.diag,g.symm c b,ab,hb]
    by_cases j : x = c
    · subst x; simp [p,g.diag,h.diag,h.symm c b,ab,hb]
    rw [show p x = x from Equiv.swap_apply_of_ne_of_ne i j]
    by_cases k : x = d
    · subst x; simp [l.bd,l.cd',l.cd,l.bd']
    by_cases m : x = e
    · subst x; simp [l.be,l.ce',l.ce,l.be']
    obtain ⟨s,r⟩ := ext _ i j k m
    rw [g.symm b x,g.symm c x,h.symm c x,h.symm b x,← r c,←r b,s]
    exact ⟨rfl,rfl⟩
  have rest (x y) (i : x ≠ b) (j : x ≠ c) (u : y ≠ b) (v : y ≠ c) :
      A x y = B x y := by
    by_cases t : x ≠ d ∧ x ≠ e
    · exact (ext x i j t.1 t.2).2 _
    by_cases w : y ≠ d ∧ y ≠ e
    · rw [g.symm,h.symm]; exact (ext y u v w.1 w.2).2 _
    have same (j) (z : ¬(j ≠ d ∧ j ≠ e)) : C j = C d := by
      by_cases u : j = d
      · rw [u]
      have r : j = e := Classical.byContradiction (fun m => z ⟨u,m⟩)
      rw [r,l.right]
    have c := (same x t).trans (same y w).symm
    rw [pr x y (nz x) c,ps x y (nz x) c]
  refine ⟨p,?_,?_⟩
  · intro x
    by_cases i : x = b
    · simp [p,i,l.left]
    by_cases j : x = c
    · simp [p,j,l.left]
    rw [show p x = x from Equiv.swap_apply_of_ne_of_ne i j]
  intro x y
  by_cases i : x = b
  · subst x; rw [show p b = c from Equiv.swap_apply_left _ _]; exact (step y).1
  by_cases j : x = c
  · subst x; rw [show p c = b from Equiv.swap_apply_right _ _]; exact (step y).2
  by_cases u : y = b
  · subst y; rw [g.symm,h.symm,show p b = c from Equiv.swap_apply_left _ _]; exact (step x).1
  by_cases v : y = c
  · subst y; rw [g.symm,h.symm,show p c = b from Equiv.swap_apply_right _ _]; exact (step x).2
  rw [show p x = x from Equiv.swap_apply_of_ne_of_ne i j,
    show p y = y from Equiv.swap_apply_of_ne_of_ne u v]
  exact rest _ _ i j u v

omit [DecidableEq W] in
theorem exterior (f : LM.Five a b c d e) (g : Simple A) (h : Simple B)
    (pr : Proper C A) (ps : Proper C B) (nz : ∀ x, N C x)
    (deg_eq : ∀ x, deg A x = deg B x) : A a b = B a b ∧ A a c = B a c := by
  have x := deg_eq b
  have y := deg_eq c
  have r := pr _ _ (nz _) l.left
  have t := ps _ _ (nz _) l.left
  simp only [deg,wt,f.sum,g.diag,h.diag,g.symm c b,h.symm c b,r,t,
    l.bd,l.bd',l.be,l.be',l.cd,l.cd',l.ce,l.ce',g.symm b a,h.symm b a,
    g.symm c a,h.symm c a,Bool.toNat_true,Bool.toNat_false] at x y
  have q : Function.Injective Bool.toNat := by
    rintro (_|_) (_|_) e <;> first | rfl | contradiction
  exact ⟨q (by omega), q (by omega)⟩

theorem solve (k : Fintype.card W ≤ 5) (g : Simple A) (h : Simple B)
    (pr : Proper C A) (ps : Proper C B) (nz : ∀ x, N C x)
    (deg_eq : ∀ x, deg A x = deg B x) (cy : cycles A = cycles B) : Ciso C C A B := by
  have k' := l.transpose g h
  have good (x) (i : x ≠ b) (j : x ≠ c) (u : x ≠ d) (v : x ≠ e) : LM.Five x b c d e :=
    LM.Five.from_card k i j u v l.bc l.sep.1 l.sep.2.1 l.sep.2.2.1 l.sep.2.2.2 l.de
  have ex (x) (i : x ≠ b) (j : x ≠ c) (u : x ≠ d) (v : x ≠ e) :
      (A x b = A x c ∨ A x d = A x e) ∧ ∀ y, A x y = B x y := by
    have f := good x i j u v
    obtain ⟨ab,ac⟩ := l.exterior f g h pr ps nz deg_eq
    obtain ⟨ad,ae⟩ := k'.exterior f.rot g h pr ps nz deg_eq
    constructor
    · have w := cy
      rw [f.cycles (l.rect g pr nz),
        f.cycles (A:=B) ⟨h,ps _ _ (nz _) l.left,ps _ _ (nz _) l.right⟩] at w
      simp only [LM.blocks,LM.rowtri,l.bd,l.bd',l.be,l.be',l.cd,l.cd',l.ce,l.ce',
        ←ab,←ac,←ad,←ae,Bool.toNat_true,Bool.toNat_false,zero_mul,one_mul,zero_add,add_zero] at w
      have t : (A x b).toNat * (A x d).toNat + (A x c).toNat * (A x e).toNat =
          (A x b).toNat * (A x e).toNat + (A x c).toNat * (A x d).toNat := by omega
      by_cases n : A x b = A x c
      · exact .inl n
      right
      have q : Function.Injective Bool.toNat := by
        rintro (_|_) (_|_) e <;> first | rfl | contradiction
      apply q
      cases t1 : A x b <;> simp [t1] at n t
      · simp [n] at t; exact t.symm
      · simpa [n] using t
    intro y
    rcases f.all y with t|t|t|t|t <;> rw [t]
    · rw [g.diag,h.diag]
    · exact ab
    · exact ac
    · exact ad
    exact ae
  by_cases s : ∀ x, x ≠ b → x ≠ c → x ≠ d → x ≠ e → A x b = A x c
  · exact l.flip_left g h pr ps nz (fun x i j u v =>
      ⟨s x i j u v,(ex x i j u v).2⟩)
  push_neg at s
  obtain ⟨x,i,j,u,v,n⟩ := s
  have f := good x i j u v
  apply k'.flip_left g h pr ps nz
  intro y m r t w
  have e : y = x := by have := f.all y; tauto
  subst y
  exact ⟨(ex x i j u v).1.resolve_left n,(ex x i j u v).2⟩

end Switch

variable [DecidableEq W] [Fintype W] [Fintype V]

theorem align_profile (k : Fintype.card W ≤ 5) (g : Simple A) (h : Simple B)
    (pr : Proper C A) (ps : Proper C B) (nz : ∀ x, N C x)
    (d : ∀ x, neigh C A x = neigh C B x) (m : ordinary A = ordinary B) :
    Ciso C C A B := by
  by_cases l : ∃ b d, A b d = true ∧ B b d = false
  · obtain ⟨_,_,t,u⟩ := l
    obtain ⟨_,_,s⟩ := make_switch k g h pr nz d t u
    exact s.solve k g h pr ps nz (deg_pro d) (cycles_pro d g h m)
  have e (x y) : A x y = B x y := by
    cases t : A x y <;> cases u : B x y
    · rfl
    · obtain ⟨v,_,a,b⟩ := opposite (d x).symm u t
      exact (l ⟨x,v,b,a⟩).elim
    · exact (l ⟨x,y,t,u⟩).elim
    rfl
  exact ⟨Equiv.refl _,fun _ => rfl,e⟩

end LC.Split

/-! ## PMSparse -/
namespace LC.Split
open ZM Pure
variable {W V : Type} [Fintype W] [Fintype V]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

omit [Fintype V] in
theorem few (k : Fintype.card W ≤ 5) (h : ¬ AtMostOne C) :
    ∀ x y u v, C x ≠ C y → C x ≠ C u → C x ≠ C v → C y ≠ C u →
      C y ≠ C v → C u ≠ C v → False := by
  classical
  unfold AtMostOne Lone at h
  push_neg at h
  obtain ⟨a,b,⟨i,ia,ne⟩,⟨j,jb,diff⟩,ab⟩ := h
  have ij : i ≠ j := fun e => ab (ia.symm.trans ((congrArg C e).trans jb))
  have aj : a ≠ j := fun e => ab ((congrArg C e).trans jb)
  have bi : b ≠ i := fun e => ab (ia.symm.trans (congrArg C e.symm))
  let U := ((Finset.univ : Finset W).erase i).erase j
  have t (w : W) : C w ∈ U.image C := by
    by_cases e : w = i
    · rw [e,ia]; exact Finset.mem_image.mpr ⟨a,by simp [U,Ne.symm ne,aj],rfl⟩
    by_cases m : w = j
    · rw [m,jb]; exact Finset.mem_image.mpr ⟨b,by simp [U,Ne.symm diff,bi],rfl⟩
    exact Finset.mem_image.mpr ⟨w,by simp [U,m,e],rfl⟩
  intro x y u v xy xu xv yu yv uv
  have inc : ({C x,C y,C u,C v} : Finset (Col V)) ⊆ U.image C := by
    simp [Finset.insert_subset_iff,t]
  have l := (Finset.card_le_card inc).trans Finset.card_image_le
  simp [U,Finset.card_erase_of_mem,Ne.symm ij,xy,xu,xv,yu,yv,uv] at l
  omega

variable [DecidableEq W]

theorem same_profile (s : Fresh C) (nz : ∀ x, N C x)
    (d : Residue R C z A B r) (k : Fintype.card W ≤ 5)
    (h : ¬ AtMostOne C) (pr : Proper C A) (ps : Proper C B) :
    ∃ p : Equiv.Perm W, (∀ x, C x = C (p x)) ∧ ∀ x, neigh C A x = neigh C B (p x) := by
  classical
  obtain ⟨p,t⟩ := neighbor_match s nz d
  have key (x) (e : C x ≠ C (p x)) : neigh C A x = fun _ => 0 := by
    funext a
    by_contra bad
    have pos : 0 < neigh C A x a := Nat.pos_of_ne_zero bad
    obtain ⟨u,ux,hu⟩ := (neighbor_iff _ _).mp pos
    subst a
    have c : C x ≠ C u := by intro q; rw [pr _ _ (nz _) q] at ux; contradiction
    have c' : C (p x) ≠ C u := by
      intro q
      rw [(t x).1,←q,anti ps nz] at pos
      exact Nat.lt_irrefl _ pos
    have l := (t x).2 (addC (C x) (C u))
    rw [cancel] at l
    rw [l] at pos
    obtain ⟨v,_,hv⟩ := (neighbor_iff _ _).mp pos
    have e1 : C x ≠ C v := by
      intro m
      rw [←m,comm (C x) (C u),←assoc] at hv
      have b := (inj (C x)) ((zz _).trans (hv.trans (comm _ _)))
      exact c' ((zero_sum _ _).mp b.symm)
    have e2 : C (p x) ≠ C v := by
      intro m
      rw [←m] at hv
      exact c ((zero_sum _ _).mp ((inj _) ((zz _).trans hv)).symm)
    have e3 : C u ≠ C v := by
      intro m
      rw [←m,←assoc] at hv
      exact e.symm ((zero_sum _ _).mp ((inj _) ((zz _).trans (hv.trans (comm _ _)))).symm)
    exact few k h x (p x) u v e c e1 c' e2 e3
  let F := fun T x => (C x,neigh C T x)
  have eq (f : Col V × (Col V → ℕ) → ℕ) : (∑ x, f (F A x)) = ∑ x, f (F B x) := by
    let o := fun x => f (C x,fun _ => 0)
    have l (x) : f (F A x) + o (p x) = f (F B (p x)) + o x := by
      simp only [F,o,← (t x).1]
      by_cases e : C x = C (p x)
      · rw [e]
      rw [key _ e,Nat.add_comm]
    have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => l x)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp p o] at q
    rw [← Equiv.sum_comp p (fun x => f (F B x))]
    exact Nat.add_right_cancel q
  obtain ⟨q,v⟩ := perm_stat _ _ eq
  exact ⟨q,fun x => congrArg Prod.fst (v x),fun x => congrArg Prod.snd (v x)⟩

end LC.Split

/-! ## PMNoLine -/
namespace LC.Split
open ZM Pure
variable {W V : Type} [Fintype W] [Fintype V]
  {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

theorem inside_pro (d : ∀ x, neigh C A x = neigh C B x) (i : V) :
    inside A (fun x => C x i) = inside B (fun x => C x i) := by
  classical
  unfold inside
  apply Finset.sum_congr rfl
  intro x _
  have t := project_neigh C A x (fun c => (C x i && c i).toNat)
  rw [d,project_neigh] at t
  simpa only [bit_mul,mul_assoc] using t.symm

variable [DecidableEq W]

theorem pull_res (d : Residue R C z A B r)
    (p : Equiv.Perm W) (e : ∀ x, C x = C (p x)) : Residue R C z A (LM.pull p B) r := by
  intro F o
  rw [LM.pull_score _ _ _ e o, o C C (LM.pull p B) B ⟨p,e,fun _ _ => rfl⟩]
  exact d _ o

theorem ord_pro (g : Simple A) (h : Simple B)
    (d : ∀ x, neigh C A x = neigh C B x) (l : Residue R C z A B r) :
    ordinary A = ordinary B := by
  have inv : Obs (fun (_ : W → Col V) => mass) := by
    rintro _ _ T U ⟨p,_,a⟩
    have e (x) : deg T x = deg U (p x) := wt_eq p (a x)
    simp only [mass,e]
    exact Equiv.sum_comp p _
  have vol : mass A = mass B := by simp only [mass,deg_pro d]
  have marked (i : Named R) :
      mass (flip A (fun x => C x i)) = mass (flip B (fun x => C x i)) := by
    have x := flip_count g (fun x => C x i)
    rw [vol,inside_pro d] at x
    exact Nat.add_right_cancel (x.trans (flip_count h _).symm)
  have q := l _ inv
  simp only [Score,vol,marked] at q
  exact Nat.add_left_cancel (Nat.add_right_cancel q)

theorem no_line (g : Simple A) (h : Simple B) (k : Fintype.card W ≤ 5)
    (nz : ∀ x, N C x) (pr : Proper C A) (ps : Proper C B)
    (s : Fresh C) (d : Residue R C z A B r) : Ciso C C A B := by
  by_cases inj : Function.Injective C
  · exact fresh_step d g h k s inj
  by_cases o : AtMostOne C
  · exact align_single s nz d g h pr ps (limited k inj) o
  obtain ⟨p,e,f⟩ := same_profile s nz d k o pr ps
  have q : Proper C (LM.pull p B) := fun x y _ t =>
    ps _ _ (nz _) ((e x).symm.trans (t.trans (e y)))
  have t (x) : neigh C A x = neigh C (LM.pull p B) x := by
    rw [f x]
    funext a
    classical
    conv_lhs => unfold neigh; rw [←Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro y _
    simp only [LM.pull,←e y]
  have m := LM.pull_simple h p
  have c := align_profile k g m pr q nz t (ord_pro g m t (pull_res d p e))
  exact LM.pull_fan c ⟨p,e,fun _ _ => rfl⟩
end LC.Split

/-! ## ZMSplit -/
namespace LC.ZM
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
variable {C L D : W → Col V} {T : Graph W} {x y : W} {a : Col V}

omit [DecidableEq W] in
theorem cnt_relabel (D : W → Col V) (p : Equiv.Perm W) : freq (D ∘ p) = freq D := by
  classical
  funext v
  exact Equiv.sum_comp p (fun i => if D i = v then 1 else 0)

omit [DecidableEq W] in
theorem second (e : freq L = freq D) {l : W} (ne : L l ≠ D l) :
    ∃ m, L m ≠ D m ∧ L l = D m := by
  classical
  by_contra bad
  have s : freq D (L l) < freq L (L l) := by
    unfold freq
    apply Finset.sum_lt_sum
    · intro i _
      by_cases t : D i = L l
      · have h : L i = D i := by
          by_contra q
          exact bad ⟨i,q,t.symm⟩
        rw [h]
      simp [t]
    exact ⟨l,Finset.mem_univ _,by simp [Ne.symm ne]⟩
  exact s.ne (congrFun e _).symm

omit [Fintype V] in
theorem no_six (k : Fintype.card W ≤ 5) (x y l m : W)
    (xy : x ≠ y) (xl : x ≠ l) (xm : x ≠ m) (yl : y ≠ l) (ym : y ≠ m) (lm : l ≠ m)
    {j i : W} (jx : j ≠ x) (jy : j ≠ y) (jl : j ≠ l) (jm : j ≠ m)
    (ix : i ≠ x) (iy : i ≠ y) (il : i ≠ l) (im : i ≠ m) : i = j := by
  by_contra b
  have t := Finset.card_le_univ ({i,j,x,y,l,m} : Finset W)
  simp [b,jx,jy,jl,jm,ix,iy,il,im,xy,xl,xm,yl,ym,lm] at t
  omega

theorem two_points (k : Fintype.card W ≤ 5)
    (xy : x ≠ y) (e : freq L = freq D) (ex : L x = D x) (ey : L y = D y)
    (toggle : ∀ i, L i ≠ D i → L i = addC a (D i)) :
    L = D ∨ ∃ l m, l ≠ m ∧ L l ≠ D l ∧ L m ≠ D m ∧ L = D ∘ Equiv.swap l m := by
  by_cases h : L = D
  · exact .inl h
  right
  obtain ⟨l,hl⟩ := Function.ne_iff.mp h
  obtain ⟨m,hm,eq⟩ := second e hl
  have lm : l ≠ m := by rintro rfl; contradiction
  have xl : x ≠ l := by rintro rfl; contradiction
  have yl : y ≠ l := by rintro rfl; contradiction
  have xm : x ≠ m := by rintro rfl; contradiction
  have ym : y ≠ m := by rintro rfl; contradiction
  let E := D ∘ Equiv.swap l m
  have ex' : L x = E x := by simp [E,Equiv.swap_apply_of_ne_of_ne xl xm,ex]
  have ey' : L y = E y := by simp [E,Equiv.swap_apply_of_ne_of_ne yl ym,ey]
  have el : L l = E l := by simp [E,eq]
  have em : L m = E m := by
    simp only [E,Function.comp_apply,Equiv.swap_apply_right]
    rw [toggle m hm,←eq,toggle l hl,cancel]
  refine ⟨l,m,lm,hl,hm,?_⟩
  suffices L = E from this
  by_contra bad
  obtain ⟨j,hj⟩ := Function.ne_iff.mp bad
  obtain ⟨i,hi,q⟩ := second (e.trans (cnt_relabel D (Equiv.swap l m)).symm) hj
  have off (t : W) (ht : L t ≠ E t) : t ≠ x ∧ t ≠ y ∧ t ≠ l ∧ t ≠ m := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> contradiction
  obtain ⟨jx,jy,jl,jm⟩ := off j hj
  obtain ⟨ix,iy,il,im⟩ := off i hi
  exact hj ((no_six k x y l m xy xl xm yl ym lm jx jy jl jm ix iy il im) ▸ q)

def rightAfter (C : W → Col V) (T : Graph W) (x y : W) :=
  pivotColors C T y ∘ Equiv.swap x y

omit [Fintype V] [Fintype W] in
theorem ends (g : Simple T) (a : C x = C y) :
    pivotColors C T x x = rightAfter C T x y x ∧
    pivotColors C T x y = rightAfter C T x y y := by
  simp [rightAfter,pivotColors,a,g.diag,g.symm x y]

omit [Fintype V] [Fintype W] in
theorem where_diff (g : Simple T) (a : C x = C y) {t : W}
    (d : pivotColors C T x t ≠ rightAfter C T x y t) :
    t ≠ x ∧ t ≠ y ∧ T x t ≠ T y t ∧
    pivotColors C T x t = addC (C x) (rightAfter C T x y t) := by
  have tx : t ≠ x := by rintro rfl; exact d (ends g a).1
  have ty : t ≠ y := by rintro rfl; exact d (ends g a).2
  refine ⟨tx,ty,?_⟩
  simp only [rightAfter,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne tx ty,pivotColors,a] at d ⊢
  by_cases u : T x t = T y t
  · exact False.elim (d (by rw [u]))
  refine ⟨u,?_⟩
  have t' : T y t = !T x t := by cases p : T x t <;> simp [p] at u ⊢ <;> simp_all
  rw [t']
  cases T x t <;> simp

theorem paired_differences (k : Fintype.card W ≤ 5) (g : Simple T)
    (xy : x ≠ y) (a : C x = C y)
    (e : freq (pivotColors C T x) = freq (pivotColors C T y)) :
    pivotColors C T x = rightAfter C T x y ∨
    ∃ l m, l ≠ m ∧ l ≠ x ∧ l ≠ y ∧ m ≠ x ∧ m ≠ y ∧
      T x l ≠ T y l ∧ T x m ≠ T y m ∧
      pivotColors C T x = rightAfter C T x y ∘ Equiv.swap l m := by
  have ee : freq (pivotColors C T x) = freq (rightAfter C T x y) :=
    e.trans (cnt_relabel _ _).symm
  rcases two_points k xy ee (ends g a).1 (ends g a).2
      (fun _ t => (where_diff g a t).2.2.2) with h|⟨l,m,lm,ll,mm,eq⟩
  · exact .inl h
  obtain ⟨lx,ly,le,_⟩ := where_diff g a ll
  obtain ⟨mx,my,me,_⟩ := where_diff g a mm
  exact .inr ⟨l,m,lm,lx,ly,mx,my,le,me,eq⟩

end LC.ZM

/-! ## ZMParity -/
namespace LC.ZM
variable {W : Type} [Fintype W] [DecidableEq W]
variable {A B : Graph W} {l m w : W}

def changes (A B : Graph W) (x : W) :=
  (Finset.univ.filter (fun y => A x y ≠ B x y)).card

omit [DecidableEq W] in
theorem pivot_parity (A B : Graph W) (p : W → Bool) (x : W) :
    (wt (change A p x) + wt (change B p x)) % 2 =
    (if p x then changes A B x else 0) % 2 := by
  unfold wt
  rw [←Finset.sum_add_distrib,Finset.sum_nat_mod]
  cases v : p x
  · have e (y : W) : ((change A p x y).toNat + (change B p x y).toNat) % 2 = 0 := by
      simp [change,v]
      omega
    simp [e]
  have e (y : W) : ((change A p x y).toNat + (change B p x y).toNat) % 2 =
      if A x y ≠ B x y then 1 else 0 := by
    by_cases t : A x y = B x y
    · simp [change,t]; omega
    rw [if_pos t]
    have u : change A p x y ≠ change B p x y := by
      simpa [change,v,Bool.xor_right_inj] using t
    rw [Bool.eq_not_of_ne u]
    cases change B p x y <;> rfl
  simp only [e,←Finset.sum_filter,changes,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one,if_true]

omit [DecidableEq W] in
theorem signature_parity (A B : Graph W) (p : W → Bool)
    (s : signature A p = signature B p) :
    (∑ x, if p x then changes A B x else 0) % 2 = 0 := by
  rw [Finset.sum_nat_mod]
  simp only [←pivot_parity]
  rw [←Finset.sum_nat_mod,Finset.sum_add_distrib]
  unfold signature at s
  omega

omit [DecidableEq W] in
theorem even_except (A B : Graph W) (p : W → Bool) (s : signature A p = signature B p)
    (lm : l ≠ m) (d : p l ≠ p m)
    (e : ∀ i, i ≠ l → i ≠ m → changes A B i % 2 = 0)
    (u : changes A B l = changes A B m) : changes A B l % 2 = 0 := by
  classical
  have t := signature_parity A B p s
  rw [Finset.sum_nat_mod] at t
  have r : (∑ i ∈ ({l,m} : Finset W), (if p i then changes A B i else 0) % 2) =
      ∑ i, (if p i then changes A B i else 0) % 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ n
    simp at n
    split
    · exact e _ n.1 n.2
    rfl
  rw [←r] at t
  have hp := Bool.eq_not_of_ne d
  cases c : p m <;> simp [lm,←u,hp,c] at t <;> exact t

def PathDelta (l m w u v : W) :=
  ((u = l ∨ u = m) ∧ v = w) ∨ (u = w ∧ (v = l ∨ v = m))

omit [DecidableEq W] in
theorem no_path (A B : Graph W) (p : W → Bool) (s : signature A p = signature B p)
    (lm : l ≠ m) (wl : w ≠ l) (wm : w ≠ m) (d : p l ≠ p m)
    (h : ∀ i j, A i j ≠ B i j ↔ PathDelta l m w i j) : False := by
  classical
  have dl : changes A B l = 1 := by
    have q : Finset.univ.filter (fun j => A l j ≠ B l j) = {w} := by
      ext x; simp [h,PathDelta,Ne.symm wl]
    simp [changes,q]
  have dm : changes A B m = 1 := by
    have q : Finset.univ.filter (fun j => A m j ≠ B m j) = {w} := by
      ext x; simp [h,PathDelta,Ne.symm wm]
    simp [changes,q]
  have e (i) (il : i ≠ l) (im : i ≠ m) : changes A B i % 2 = 0 := by
    by_cases v : i = w
    · have q : Finset.univ.filter (fun j => A i j ≠ B i j) = {l,m} := by
        ext x; simp [h,PathDelta,il,im,v,wl,wm]
      simp [changes,q,lm]
    have q : Finset.univ.filter (fun j => A i j ≠ B i j) = ∅ := by
      ext x; simp [h,PathDelta,il,im,v]
    simp [changes,q]
  have t := even_except A B p s lm d e (dl.trans dm.symm)
  rw [dl] at t
  contradiction

end LC.ZM

/-! ## ZMSwap -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W]
variable {C : W → Col V} {T : Graph W} {x y l m w : W}

structure Four (x y l m : W) : Prop where
  xy : x ≠ y
  lx : l ≠ x
  ly : l ≠ y
  mx : m ≠ x
  my : m ≠ y
  lm : l ≠ m

def Away (x y l m w : W) := w ≠ x ∧ w ≠ y ∧ w ≠ l ∧ w ≠ m

def PairSwap (x y l m : W) := (Equiv.swap l m).trans (Equiv.swap x y)

theorem Four.left (e : Four x y l m) : PairSwap x y l m x = y ∧ PairSwap x y l m y = x := by
  simp [PairSwap,Equiv.swap_apply_of_ne_of_ne (Ne.symm e.lx) (Ne.symm e.mx),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm e.ly) (Ne.symm e.my)]

theorem Four.right (e : Four x y l m) : PairSwap x y l m l = m ∧ PairSwap x y l m m = l := by
  simp [PairSwap,Equiv.swap_apply_of_ne_of_ne e.lx e.ly,Equiv.swap_apply_of_ne_of_ne e.mx e.my]

theorem Away.fixed (e : Away x y l m w) : PairSwap x y l m w = w := by
  simp [PairSwap,Equiv.swap_apply_of_ne_of_ne e.1 e.2.1,
    Equiv.swap_apply_of_ne_of_ne e.2.2.1 e.2.2.2]

theorem Four.fold (e : Four x y l m) (u : W) : PairSwap x y l m (PairSwap x y l m u) = u := by
  by_cases a : u = x
  · rw [a,e.left.1,e.left.2]
  by_cases b : u = y
  · rw [b,e.left.2,e.left.1]
  by_cases c : u = l
  · rw [c,e.right.1,e.right.2]
  by_cases d : u = m
  · rw [d,e.right.2,e.right.1]
  have h : Away x y l m u := ⟨a,b,c,d⟩
  rw [h.fixed,h.fixed]

def MatchXY (T : Graph W) (x y l m : W) :=
  ∀ i, T x i = T y (PairSwap x y l m i)

theorem Four.cross (e : Four x y l m) (g : Simple T) (a : C x = C y)
    (nz : C x ≠ nilC)
    (h : pivotColors C T x = rightAfter C T x y ∘ Equiv.swap l m)
    (same : C l = C m) : MatchXY T x y l m := by
  intro i
  by_cases u : i = x
  · rw [u,e.left.1,g.diag,g.diag]
  by_cases v : i = y
  · rw [v,e.left.2,g.symm]
  have s : C i = C (PairSwap x y l m i) := by
    by_cases t : i = l
    · rw [t,e.right.1,same]
    by_cases j : i = m
    · rw [j,e.right.2,same]
    have t' : Away x y l m i := ⟨u,v,t,j⟩
    rw [t'.fixed]
  have k : pivotColors C T x i = pivotColors C T y (PairSwap x y l m i) := congrFun h i
  unfold pivotColors at k
  rw [←s,←a] at k
  by_contra bad
  rw [Bool.eq_not_of_ne bad] at k
  cases t : T y (PairSwap x y l m i) <;> simp [t,moved nz] at k
  exact moved nz (C i) k.symm

omit [DecidableEq W] in
theorem first_colors (a : C x = C y) {i j : W}
    (e : pivotColors C T x i = pivotColors C T y j)
    (b : T x i = T y j) : C i = C j := by
  simp only [pivotColors,←a,b] at e
  split at e
  · exact inj _ e
  exact e

theorem first_when (e : Four x y l m)
    (a : C x = C y)
    (h : pivotColors C T x = rightAfter C T x y ∘ Equiv.swap l m)
    (ne : T x m ≠ T y m) (split : T x l ≠ T x m) : C l = C m := by
  apply first_colors a
  · simpa [rightAfter,Equiv.swap_apply_of_ne_of_ne e.mx e.my] using congrFun h l
  rw [Bool.eq_not_of_ne split,Bool.eq_not_of_ne ne,Bool.not_not]

omit [DecidableEq W] in
theorem first_separates (same : C l = C m) (nz : C x ≠ nilC) (split : T x l ≠ T x m) :
    pivotColors C T x l ≠ pivotColors C T x m := by
  simp only [pivotColors,same,Bool.eq_not_of_ne split]
  cases T x m
  · simpa using moved nz (C m)
  simpa using (Ne.symm (moved nz (C m)))

theorem difference_swap (b : MatchXY T x y l m)
    (i j : W) :
    lc T x i j ≠ lc T y (PairSwap x y l m i) (PairSwap x y l m j) ↔
      T i j ≠ T (PairSwap x y l m i) (PairSwap x y l m j) := by
  simp only [lc,b i,b j,(PairSwap x y l m).injective.ne_iff,Bool.xor_left_inj,ne_eq]

def Gap (T : Graph W) (x y l m : W) (i j : W) :=
  T i j ≠ T (PairSwap x y l m i) (PairSwap x y l m j)

theorem gap_shape (g : Simple T) (e : Four x y l m) (b : MatchXY T x y l m)
    {i j : W} (h : Gap T x y l m i j) :
    ((i = l ∨ i = m) ∧ Away x y l m j ∧ T l j ≠ T m j) ∨
    ((j = l ∨ j = m) ∧ Away x y l m i ∧ T l i ≠ T m i) := by
  have off (u v : W) (d : Gap T x y l m u v) : u ≠ x ∧ u ≠ y := by
    constructor
    · rintro rfl
      apply d; rw [e.left.1,b]
    · rintro rfl
      apply d; rw [e.left.2,b _,e.fold]
  obtain ⟨ix,iy⟩ := off i j h
  have rev : Gap T x y l m j i := by unfold Gap; rw [g.symm j i,g.symm (PairSwap x y l m j)]; exact h
  obtain ⟨jx,jy⟩ := off j i rev
  have force (u v : W) (uv : Gap T x y l m u v) (vx : v ≠ x) (vy : v ≠ y)
      (p : u = l ∨ u = m) : Away x y l m v ∧ T l v ≠ T m v := by
    have vl : v ≠ l := by
      intro t
      apply uv
      rcases p with q|q
      · rw [q,t,e.right.1,g.diag,g.diag]
      rw [q,t,e.right.1,e.right.2,g.symm]
    have vm : v ≠ m := by
      intro t
      apply uv
      rcases p with q|q
      · rw [q,t,e.right.1,e.right.2,g.symm]
      rw [q,t,e.right.2,g.diag,g.diag]
    have w : Away x y l m v := ⟨vx,vy,vl,vm⟩
    refine ⟨w,fun bad => uv ?_⟩
    rcases p with q|q
    · rw [q,e.right.1,w.fixed,bad]
    rw [q,e.right.2,w.fixed,bad]
  by_cases u : i = l ∨ i = m
  · exact .inl ⟨u,force _ _ h jx jy u⟩
  by_cases v : j = l ∨ j = m
  · exact .inr ⟨v,force _ _ rev ix iy v⟩
  have ai : Away x y l m i := ⟨ix,iy,not_or.mp u⟩
  have aj : Away x y l m j := ⟨jx,jy,not_or.mp v⟩
  exact False.elim (h (by rw [ai.fixed,aj.fixed]))

end LC.ZM

/-! ## ZMOrbit -/
namespace LC.ZM
variable {V W : Type} [Fintype V] [Fintype W]
variable {a b c : Col V} {C D : W → Col V} {T U : Graph W} {x y : W}

structure Double (C D : W → Col V) (a b : Col V) : Prop where
  diff : a ≠ b
  nz : a ≠ nilC
  nz' : b ≠ nilC
  change : delta C D nilC ≠ 0
  pre : 1 ≤ cnt C a
  pre' : 1 ≤ cnt C b
  post : 1 ≤ cnt D a
  post' : 1 ≤ cnt D b
  odd : ∀ v, delta C D (addC a v) = -delta C D v
  odd' : ∀ v, delta C D (addC b v) = -delta C D v

theorem double_of_match (g : Simple T) (h : Simple U)
    (m : freq (pivotColors C T x) = freq (pivotColors C U y))
    (act : delta C (pivotColors C T x) nilC ≠ 0)
    (ne : C x ≠ C y) : Double C (pivotColors C T x) (C x) (C y) := by
  have e : cnt (pivotColors C T x) = cnt (pivotColors C U y) := by
    funext v; simp only [cnt,m]
  have d : delta C (pivotColors C T x) = delta C (pivotColors C U y) := by
    funext v; simp only [delta,e]
  refine ⟨ne,center_nz act,center_nz (d ▸ act),act,cnt_mem C x,cnt_mem C y,
    post_center g C x,?_,shift C T x,?_⟩
  · rw [e]; exact post_center h C y
  rw [d]; exact shift C U y

def Outside (a b z : Col V) : Prop :=
  z ≠ nilC ∧ z ≠ a ∧ z ≠ b ∧ z ≠ addC a b

theorem Double.orbit (h : Double C D a b) (u : Col V) :
    delta C D (addC (addC a b) u) = delta C D u := by
  rw [assoc,h.odd,h.odd',neg_neg]

theorem Double.base (h : Double C D a b) :
    delta C D a = -delta C D nilC ∧ delta C D b = -delta C D nilC ∧
      delta C D (addC a b) = delta C D nilC := by
  simpa only [zz] using And.intro (h.odd nilC) (And.intro (h.odd' nilC) (h.orbit nilC))

theorem Double.limit (h : Double C D a b) (k : Fintype.card W ≤ 5) :
    cnt C a + cnt C b + cnt C nilC + cnt C (addC a b) ≤ 5 := by
  classical
  have z := (zero_sum a b).not.mpr h.diff
  have p := cnt_sum C {a,b,nilC,addC a b}
  have t := moved h.nz b
  have u : addC a b ≠ a := by rw [comm]; exact moved h.nz' a
  simp [h.diff,h.nz,h.nz',Ne.symm z,Ne.symm t,Ne.symm u] at p
  omega

theorem Double.requirement (h : Double C D a b) :
    (cnt C a + cnt C b + cnt C nilC + cnt C (addC a b) ≥ 4) ∧
    (2 * delta C D nilC + 2 ≤ cnt C a + cnt C b) ∧
    (-2 * delta C D nilC ≤ cnt C nilC + cnt C (addC a b)) := by
  obtain ⟨aa,bb,ab⟩ := h.base
  have za := h.change
  have v := h.pre
  have w := h.pre'
  have i := h.post
  have j := h.post'
  have k := cnt_nonneg C nilC
  have l := cnt_nonneg C (addC a b)
  have m := cnt_nonneg D nilC
  have n := cnt_nonneg D (addC a b)
  unfold delta at *
  omega

theorem Double.unit_change (h : Double C D a b) (k : Fintype.card W ≤ 5) :
    (delta C D nilC = 1 ∧ 2 ≤ cnt C a ∧ 2 ≤ cnt C b) ∨
    (delta C D nilC = -1 ∧ 1 ≤ cnt C nilC ∧ 1 ≤ cnt C (addC a b)) := by
  obtain ⟨aa,bb,ab⟩ := h.base
  have za := h.change
  have v := h.pre
  have w := h.pre'
  have i := h.post
  have j := h.post'
  have p := h.limit k
  have l := cnt_nonneg C nilC
  have m := cnt_nonneg C (addC a b)
  have n := cnt_nonneg D nilC
  have q := cnt_nonneg D (addC a b)
  unfold delta at *
  omega

omit [Fintype V] in
theorem Outside.left {z : Col V} (hz : Outside a b z) :
    Outside a b (addC a z) := by
  obtain ⟨w,u,v,t⟩ := hz
  exact ⟨(zero_sum _ _).not.mpr (Ne.symm u),
    fun e => w ((inj a) (e.trans (zz _).symm)),
    fun e => t (by rw [←e,cancel]),
    fun e => v ((inj a) e)⟩

omit [Fintype V] in
theorem Outside.right {z : Col V} (hz : Outside a b z) :
    Outside a b (addC b z) := by
  obtain ⟨w,u,v,t⟩ := hz
  rw [comm a b] at t
  refine ⟨(zero_sum _ _).not.mpr (Ne.symm v),fun e => t (by rw [←e,cancel]),
    fun e => w ((inj b) (e.trans (zz _).symm)),?_⟩
  rw [comm a b]
  exact fun e => u ((inj b) e)

theorem Double.outside_limit (h : Double C D a b) (k : Fintype.card W ≤ 5)
    {z t : Col V} (hz : Outside a b z) (ht : Outside a b t) (ne : z ≠ t) :
    cnt C z + cnt C t ≤ 1 := by
  classical
  have nil := (zero_sum a b).not.mpr h.diff
  have s := moved h.nz b
  have u : addC a b ≠ a := by rw [comm]; exact moved h.nz' a
  have p := cnt_sum C {z,t,a,b,nilC,addC a b}
  obtain ⟨z1,z2,z3,z4⟩ := hz
  obtain ⟨t1,t2,t3,t4⟩ := ht
  simp [h.diff,h.nz,h.nz',Ne.symm nil,Ne.symm s,Ne.symm u,ne,
    z1,z2,z3,z4,t1,t2,t3,t4] at p
  have l := h.requirement.1
  omega

theorem Double.outside (h : Double C D a b) (k : Fintype.card W ≤ 5)
    {z : Col V} (hz : Outside a b z) : delta C D z = 0 := by
  have nonneg (t : Col V) (q : Outside a b t) : 0 ≤ delta C D t := by
    have u := (zero_sum a b).not.mpr h.diff
    have n := Ne.symm (moved u t)
    have l : Outside a b (addC (addC a b) t) := by rw [assoc]; exact q.right.left
    have lim := h.outside_limit k q l n
    have p := h.orbit t
    have v := cnt_nonneg D t
    have w := cnt_nonneg D (addC (addC a b) t)
    unfold delta at *
    omega
  have t := nonneg z hz
  have s := nonneg (addC a z) hz.left
  rw [h.odd] at s
  omega

end LC.ZM

/-! ## ZMMatched -/
namespace LC.ZM
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {R : V → Bool} {G H : Graph V} {e f : Frame R W}

omit [DecidableEq V] [DecidableEq W] in
theorem act_zero (C : W → Col V) (z : Col V) (i : V) (u : z i = false) :
    freq (actColor C z i) nilC = freq C nilC := by
  classical
  have cond (x : W) : actColor C z i x = nilC ↔ C x = nilC := by
    cases t : C x i
    · simp [actColor,t]
    · have ne : C x ≠ nilC := by
        intro h
        rw [h] at t
        contradiction
      have ne' : C x ≠ z := by intro h; rw [h,u] at t; contradiction
      simp [actColor,t,zero_sum,ne,ne']
  simp only [freq,cond]

omit [DecidableEq W] in
theorem active_free (g : Simple G) (h : Simple H) (a : Agree e f G H)
    {x : W} {v : V} (m : Iso R (lc G (e x)) (lc H v))
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0) :
    ¬ R v = true := by
  intro r
  have eq := freq_eq e f m
  rw [palette_pivot g,palette_labeled h f (⟨v,r⟩ : Named R),←agree_cols a] at eq
  have u := congrFun eq nilC
  rw [act_zero _ _ v (by simp [col,h.diag])] at u
  exact act (by simp only [delta,cnt,u,sub_self])

omit [DecidableEq W] [Fintype W] in
theorem pivot_clique (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) {x y : W} (m : Iso R (lc G (e x)) (lc H (f y))) :
    ∀ i j, i ≠ j → (palette e G x i && palette e G x j) =
      (palette e G y i && palette e G y j) := by
  obtain ⟨p,t⟩ := m
  intro i j ij
  conv_rhs => rw [agree_cols a]
  cases u : R i
  · simp [palette,col,u]
  cases v : R j
  · simp [palette,col,v]
  have l := t.2 i j
  rw [t.1 _ u,t.1 _ v] at l
  simp only [lc,ij,ne_eq,not_false_eq_true,decide_true,Bool.true_and,
    fixed_graph g h d u v,g.symm (e x).val i,g.symm (e x).val j,
    h.symm (f y).val i,h.symm (f y).val j] at l
  simp only [palette,col,u,v,Bool.true_and]
  exact Bool.xor_right_inj.mp l

omit [DecidableEq W] [Fintype V] [Fintype W] in
theorem unit_of_diff {a b : Col V} (nz : a ≠ nilC) (ne : a ≠ b)
    (cl : ∀ i j, i ≠ j → (a i && a j) = (b i && b j)) : ∃ i, a = oneCol i := by
  have l : ¬ Mult a := fun t => ne (clq cl t)
  have x : ∃ i, a i = true := by
    by_contra q
    exact nz (by funext i; simpa only [nilC,Bool.not_eq_true] using not_exists.mp q i)
  obtain ⟨i,t⟩ := x
  refine ⟨i,?_⟩
  funext j
  by_cases u : j = i
  · simp [oneCol,u,t]
  have w : ¬a j = true := fun b => l ⟨j,i,u,b,t⟩
  simp [oneCol,u,w]

omit [DecidableEq W] in
theorem pivot_freq (g : Simple G) (h : Simple H) (a : Agree e f G H)
    {x y : W} (m : Iso R (lc G (e x)) (lc H (f y))) :
    freq (pivotColors (palette e G) (part e G) x) =
    freq (pivotColors (palette e G) (part f H) y) := by
  simpa only [palette_pivot g,palette_pivot h,←agree_cols a] using freq_eq e f m

omit [DecidableEq W] in
theorem active_pair (g : Simple G) (h : Simple H) (d : Deck R G H)
    (a : Agree e f G H) {x y : W} (m : Iso R (lc G (e x)) (lc H (f y)))
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0)
    (ne : palette e G x ≠ palette e G y) :
    Double (palette e G) (pivotColors (palette e G) (part e G) x) (palette e G x) (palette e G y)
      ∧ ∃ i j : V, i ≠ j ∧ palette e G x = oneCol i ∧ palette e G y = oneCol j := by
  have p := double_of_match (g.part_simple e) (h.part_simple f) (pivot_freq g h a m) act ne
  have c := pivot_clique g h d a m
  obtain ⟨i,hi⟩ := unit_of_diff p.nz ne c
  obtain ⟨j,hj⟩ := unit_of_diff p.nz' ne.symm (fun u v t => (c u v t).symm)
  exact ⟨p,i,j,fun e => ne (hi.trans (e ▸ hj.symm)),hi,hj⟩

end LC.ZM

/-! ## ZMFirst -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {C : W → Col V} {T : Graph W} {x y l m : W}

theorem first_equal (k : Fintype.card W ≤ 5) (g : Simple T) (e : Four x y l m)
    (b : MatchXY T x y l m) (p : W → Bool) (d : p l ≠ p m)
    (s : signature (lc T x) p =
      signature (fun i j => lc T y (PairSwap x y l m i) (PairSwap x y l m j)) p) :
    ∀ i j, lc T x i j = lc T y (PairSwap x y l m i) (PairSwap x y l m j) := by
  intro i j
  by_contra bad
  have gap : Gap T x y l m i j := (difference_swap b i j).mp bad
  have ex : ∃ w, Away x y l m w ∧ T l w ≠ T m w := by
    rcases gap_shape g e b gap with ⟨_,z⟩|⟨_,z⟩
    · exact ⟨_,z⟩
    exact ⟨_,z⟩
  obtain ⟨w,hw,ne⟩ := ex
  have uniq (a : W) (ha : Away x y l m a) : a = w :=
    no_six k x y l m e.xy e.lx.symm e.mx.symm e.ly.symm e.my.symm e.lm
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  apply no_path _ _ p s e.lm hw.2.2.1 hw.2.2.2 d
  intro u v
  rw [difference_swap b]
  constructor
  · intro h
    rcases gap_shape g e b h with ⟨a,z,_⟩|⟨a,z,_⟩
    · exact .inl ⟨a,uniq v z⟩
    exact .inr ⟨uniq u z,a⟩
  rintro (⟨a|a,z⟩|⟨z,a|a⟩)
  · rw [a,z,e.right.1,hw.fixed]; exact ne
  · rw [a,z,e.right.2,hw.fixed]; exact ne.symm
  · rw [a,z,e.right.1,hw.fixed,g.symm w l,g.symm w m]; exact ne
  rw [a,z,e.right.2,hw.fixed,g.symm w l,g.symm w m]; exact ne.symm

omit [Fintype W] in
theorem twins_equal (g : Simple T) (a : C x = C y) (nz : C x ≠ nilC)
    (h : pivotColors C T x = rightAfter C T x y) :
    ∀ i j, lc T x i j = lc T y (Equiv.swap x y i) (Equiv.swap x y j) := by
  let p := Equiv.swap x y
  have edge (i : W) : T x i = T y (p i) := by
    by_cases u : i = x
    · simp [p,u,g.diag]
    by_cases v : i = y
    · simp [p,v,g.symm x y]
    have e := congrFun h i
    simp only [rightAfter,Function.comp_apply,pivotColors,←a,
      Equiv.swap_apply_of_ne_of_ne u v] at e
    rw [show p i = i from Equiv.swap_apply_of_ne_of_ne u v]
    by_contra bad
    rw [Bool.eq_not_of_ne bad] at e
    cases t : T y i <;> simp [t,moved nz] at e
    exact moved nz (C i) e.symm
  have edge' (i : W) : T y i = T x (p i) := by
    rw [edge]; simp [p]
  have keep (i j : W) : T i j = T (p i) (p j) := by
    by_cases u : i = x
    · rw [u,edge,show p x = y from Equiv.swap_apply_left x y]
    by_cases v : i = y
    · rw [v,edge',show p y = x from Equiv.swap_apply_right x y]
    rw [show p i = i from Equiv.swap_apply_of_ne_of_ne u v]
    by_cases jx : j = x
    · rw [jx,g.symm i x,edge,show p i = i from Equiv.swap_apply_of_ne_of_ne u v,
        show p x = y from Equiv.swap_apply_left _ _,g.symm i y]
    by_cases jy : j = y
    · rw [jy,g.symm i y,edge',show p i = i from Equiv.swap_apply_of_ne_of_ne u v,
        show p y = x from Equiv.swap_apply_right _ _,g.symm i x]
    rw [show p j = j from Equiv.swap_apply_of_ne_of_ne jx jy]
  intro i j
  change lc T x i j = lc T y (p i) (p j)
  simp only [lc,keep i j,edge i,edge j,p.injective.ne_iff]

variable [DecidableEq V] [Fintype V] {R : V → Bool} {G H : Graph V} {f : Frame R W}

omit [Fintype W] [DecidableEq W] [DecidableEq V] [Fintype V] in
theorem align_cols (f : Frame R W) (p : Equiv.Perm W)
    (e : ∀ i, palette f G i = palette f H (p i)) :
    Agree f (p.trans f) G H := by
  intro i ri
  funext j
  simpa [palette,col,row,ri] using congrFun (e j) i

theorem same_first {K : Graph V} (g : Simple K) (e : Frame R W)
    (d : Deck R (lc K (e x)) (lc K (e y))) (k : Fintype.card W ≤ 5)
    (a : palette e K x = palette e K y) (nz : palette e K x ≠ nilC)
    (v : Four x y l m)
    (h : pivotColors (palette e K) (part e K) x =
      rightAfter (palette e K) (part e K) x y ∘ Equiv.swap l m)
    (ne : part e K x m ≠ part e K y m)
    (split : part e K x l ≠ part e K x m) :
    Iso R (lc K (e x)) (lc K (e y)) := by
  let p := PairSwap x y l m
  have aa : Agree e (p.trans e) (lc K (e x)) (lc K (e y)) := by
    apply align_cols
    intro i
    rw [palette_pivot g,palette_pivot g,h]
    rfl
  have t := first_when v a h ne split
  have sep := first_separates t nz split
  have sep' : palette e (lc K (e x)) l ≠ palette e (lc K (e x)) m := by
    rwa [palette_pivot g]
  obtain ⟨i,ii⟩ := Function.ne_iff.mp sep'
  have ri : R i = true := by
    by_contra q
    have u := Bool.not_eq_true _ |>.mp q
    simp [palette,col,u] at ii
  have ii' : row e (lc K (e x)) i l ≠ row e (lc K (e x)) i m := by
    simpa [palette,col,ri,row] using ii
  have px : part e (lc K (e x)) = lc (part e K) x := part_eq _ _ _
  have py : part (p.trans e) (lc K (e y)) =
      fun i j => lc (part e K) y (p i) (p j) := by
    funext i j
    change part e (lc K (e y)) (p i) (p j) = _
    rw [part_eq]
    rfl
  have s := signature_eq (g.lc_simple _) (g.lc_simple _) d aa i ri
  rw [px,py] at s
  apply glue (g.lc_simple _) (g.lc_simple _)
    (fun _ _ u w => fixed_graph (g.lc_simple _) (g.lc_simple _) d u w)
    e (p.trans e) (Equiv.refl _) (fun i r j => congrFun (aa i r) j)
  rw [px,py]
  exact first_equal k (g.part_simple _) v (v.cross (g.part_simple _) a nz h t) _ ii' s

end LC.ZM

/-! ## ZMCommon -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {x y l m : W}

structure Fork (C : W → Col V) (T : Graph W) (x y l m : W) : Prop extends Four x y l m where
  eq : C x = C y
  nz : C x ≠ nilC
  aligned : pivotColors C T x = rightAfter C T x y ∘ Equiv.swap l m
  xl : T x l = true
  xm : T x m = true
  yl : T y l = false
  ym : T y m = false

omit [Fintype W] in
theorem Fork.both {C : W → Col V} {T : Graph W} (h : Fork C T x y l m) :
    addC (C x) (C l) = C m ∧ addC (C x) (C m) = C l := by
  constructor
  · have t : pivotColors C T x l = pivotColors C T y (PairSwap x y l m l) := congrFun h.aligned l
    simpa [h.toFour.right.1,pivotColors,h.xl,h.ym] using t
  have t : pivotColors C T x m = pivotColors C T y (PairSwap x y l m m) := congrFun h.aligned m
  simpa [h.toFour.right.2,pivotColors,h.xm,h.yl] using t

omit [Fintype W] in
theorem Fork.tail {C : W → Col V} {T : Graph W} (h : Fork C T x y l m)
    {w : W} (q : Away x y l m w) : T x w = T y w := by
  have t : pivotColors C T x w = pivotColors C T y (PairSwap x y l m w) := congrFun h.aligned w
  rw [q.fixed,pivotColors,pivotColors,←h.eq] at t
  by_contra bad
  rw [Bool.eq_not_of_ne bad] at t
  cases b : T y w <;> simp [b,moved h.nz] at t
  exact moved h.nz (C w) t.symm

variable [DecidableEq V] [Fintype V] {R : V → Bool} {G H : Graph V}

theorem same_reduction {K : Graph V} (g : Simple K) (e : Frame R W)
    (d : Deck R (lc K (e x)) (lc K (e y))) (k : Fintype.card W ≤ 5)
    (a : palette e K x = palette e K y) (nz : palette e K x ≠ nilC)
    (eq : freq (pivotColors (palette e K) (part e K) x) =
      freq (pivotColors (palette e K) (part e K) y)) :
    Iso R (lc K (e x)) (lc K (e y)) ∨
    ∃ l m, Fork (palette e K) (part e K) x y l m ∨ Fork (palette e K) (part e K) y x l m := by
  by_cases t : x = y
  · subst x; exact .inl ⟨Equiv.refl _, fun _ _ => rfl,fun _ _ => rfl⟩
  rcases paired_differences k (g.part_simple e) t a eq with h|⟨l,m,lm,lx,ly,mx,my,ne,ne',hh⟩
  · left
    have aa : Agree e ((Equiv.swap x y).trans e) (lc K (e x)) (lc K (e y)) := by
      apply align_cols
      intro i
      rw [palette_pivot g,palette_pivot g,h]
      rfl
    apply glue (g.lc_simple _) (g.lc_simple _)
      (fun _ _ u w => fixed_graph (g.lc_simple _) (g.lc_simple _) d u w)
      e ((Equiv.swap x y).trans e) (Equiv.refl _) (fun i r j => congrFun (aa i r) j)
    intro i j
    change part e (lc K (e x)) i j =
      part e (lc K (e y)) (Equiv.swap x y i) (Equiv.swap x y j)
    rw [part_eq,part_eq]
    exact twins_equal (g.part_simple e) a nz h i j
  have z : Four x y l m := ⟨t,lx,ly,mx,my,lm⟩
  by_cases split : part e K x l = part e K x m
  · right
    refine ⟨l,m,?_⟩
    have yl := Bool.eq_not_of_ne ne.symm
    have ym := Bool.eq_not_of_ne ne'.symm
    cases xc : part e K x m
    · right
      have h' : pivotColors (palette e K) (part e K) y =
          rightAfter (palette e K) (part e K) y x ∘ Equiv.swap l m := by
        funext i
        have w := congrFun hh (PairSwap x y l m i)
        change _ = pivotColors (palette e K) (part e K) y
          (PairSwap x y l m (PairSwap x y l m i)) at w
        rw [z.fold] at w
        unfold rightAfter
        rw [Equiv.swap_comm y x]
        exact w.symm
      exact ⟨⟨Ne.symm t,ly,lx,my,mx,lm⟩,a.symm,a ▸ nz,h',by simp [yl,split,xc],
        by simp [ym,xc],split.trans xc,xc⟩
    exact .inl ⟨z,a,nz,hh,split.trans xc,xc,by simp [yl,split,xc],by simp [ym,xc]⟩
  exact .inl (same_first g e d k a nz z hh ne' split)

omit [Fintype V] in
theorem post_iso {J : Graph V} (d : Deck R G H) (u : Iso R H J) : Deck R G J := by
  obtain ⟨σ,m⟩ := d
  obtain ⟨p,h⟩ := u
  refine ⟨σ.trans p,?_⟩
  intro v
  obtain ⟨q,l⟩ := m v
  exact ⟨q.trans p,fun j r => by rw [Equiv.trans_apply,l.1 j r,h.1 j r],
    fun i j => (l.2 i j).trans ((h.complement (σ v)).2 _ _)⟩

omit [Fintype V] [DecidableEq V] in
theorem merge_iso {J : Graph V} (s : Iso R G J) (t : Iso R J H) : Iso R G H := by
  obtain ⟨p,h⟩ := s
  obtain ⟨q,l⟩ := t
  exact ⟨p.trans q,fun i r => by rw [Equiv.trans_apply,h.1 i r,l.1 i r],
    fun i j => (h.2 i j).trans (l.2 _ _)⟩

omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem reverse_center {p : Equiv.Perm V} {v : V}
    (e : Frame R W) (h : Simple H)
    (m : Maps R (lc G (e x)) (lc H v) p) (r : R v = false) :
    ∃ y, p (e y) = v ∧ Iso R (lc (lc G (e x)) (e y)) H := by
  have q : ¬ R (p.symm v) = true := by rw [←m.colors,p.apply_symm_apply,r]; simp
  let y := e.symm ⟨p.symm v,q⟩
  have eq : p (e y) = v := by simp [y]
  exact ⟨y,eq,p,by simpa only [eq,twice h] using m.complement (e y)⟩

end LC.ZM

/-! ## ZMReduction -/
namespace LC.ZM
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable {G H : Graph V} {R : V → Bool} {e f : Frame R W} {x y : W}

def Forked (K : Graph V) (e : Frame R W) :=
  ∃ x y l m : W, Fork (palette e K) (part e K) x y l m ∧
    Deck R (lc K (e x)) (lc K (e y)) ∧
    freq (palette e (lc K (e x))) nilC ≠ freq (palette e K) nilC

omit [Fintype V] [DecidableEq W] [Fintype W] in
theorem center_kept (G : Graph V) (e : Frame R W) (x : W) (g : Simple G) :
    palette e (lc G (e x)) x = palette e G x := by
  funext i
  simp [palette,col,lc,g.diag]

omit [Fintype V] [DecidableEq W] [Fintype W] in
theorem inverse_color (h : Simple H) {p : Equiv.Perm V} {z : W}
    (m : Maps R (lc G (e x)) (lc H (f z)) p) (u : p (e y) = f z) :
    palette e (lc G (e x)) y = palette f H z := by
  rw [←center_kept H f z h]
  funext i
  cases t : R i
  · simp [palette,col,t]
  simp only [palette,col,m.2 i (e y),u,m.1 i t]

omit [DecidableEq W] in
theorem equal_frequency (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (e : Frame R W) :
    freq (palette e G) = freq (palette e H) := by
  have k' : wt (fun x => !R x) ≤ 5 := by rw [←card_free,←Fintype.card_congr e]; exact k
  obtain ⟨u,t⟩ := align_frame g h d r k' e
  rw [agree_cols t]
  exact freq_eq u e ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ => rfl⟩

theorem active_reduction (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H) {v : V}
    (m : Iso R (lc G (e x)) (lc H v))
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0) :
    Iso R G H ∨ Forked (lc G (e x)) e ∨
    ∃ z : W, (f z).val = v ∧
      Double (palette e G) (pivotColors (palette e G) (part e G) x) (palette e G x) (palette e G z)
      ∧ ∃ i j : V, i ≠ j ∧ palette e G x = oneCol i ∧ palette e G z = oneCol j := by
  have free := active_free g h a m act
  let z := f.symm ⟨v,free⟩
  have vz : (f z).val = v := by simp [z]
  rw [←vz] at m
  by_cases c : palette e G x = palette e G z
  · obtain ⟨p,mm⟩ := m
    obtain ⟨y,w,o⟩ := reverse_center e h mm (by simpa using (f z).property)
    let K := lc G (e x)
    have kg : Simple K := g.lc_simple _
    have t : lc K (e x) = G := twice g _
    have deck : Deck R (lc K (e x)) (lc K (e y)) := by
      rw [t]; exact post_iso d o.symm
    have eq : palette e K x = palette e K y := by
      rw [inverse_color h mm w,←agree_cols a,center_kept _ _ _ g,c]
    have nz : palette e K x ≠ nilC := by
      rw [center_kept _ _ _ g]
      exact center_nz act
    have fe := equal_frequency (kg.lc_simple _) (kg.lc_simple _) deck r k e
    have pe := fe
    rw [palette_pivot kg,palette_pivot kg] at pe
    have changed : freq (palette e (lc K (e x))) nilC ≠ freq (palette e K) nilC := by
      rw [t,palette_pivot g]
      intro q; exact act (by simp only [delta,cnt,q,sub_self])
    rcases same_reduction kg e deck k eq nz pe with j|⟨l,m,q|q⟩
    · rw [t] at j; exact .inl (merge_iso j o)
    · exact .inr (.inl ⟨x,y,l,m,q,deck,changed⟩)
    · rw [fe] at changed
      exact .inr (.inl ⟨y,x,l,m,q,deck.symm,changed⟩)
  exact .inr (.inr ⟨z,vz,active_pair g h d a m act c⟩)

end LC.ZM

/-! ## ZMFork -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W]
variable {C : W → Col V} {T A B : Graph W} {x y l m w : W}

def opp (T : Graph W) (x y l m : W) : Graph W :=
  fun i j => lc T y (PairSwap x y l m i) (PairSwap x y l m j)

theorem opp_simple (g : Simple T) (x y l m : W) : Simple (opp T x y l m) :=
  ⟨fun _ => (g.lc_simple _).diag _,fun _ _ => (g.lc_simple _).symm _ _⟩

theorem Fork.centers (h : Fork C T x y l m) (g : Simple T) :
    lc T x x l = true ∧ lc T x x m = true ∧
    opp T x y l m x l = false ∧ opp T x y l m x m = false ∧
    lc T x y l = T x y ∧ lc T x y m = T x y ∧
    opp T x y l m y l = true ∧ opp T x y l m y m = true := by
  have e := h.toFour
  simp [opp,e.left.1,e.left.2,e.right.1,e.right.2,lc,g.diag,
    Ne.symm h.ly,Ne.symm h.my,h.xl,h.xm,h.yl,h.ym]

theorem Fork.inner (h : Fork C T x y l m) (g : Simple T) :
    lc T x l m = !T l m ∧ opp T x y l m l m = T l m := by
  simp [lc,opp,h.toFour.right.1,h.toFour.right.2,h.lm,h.xl,h.xm,h.yl,h.ym,g.symm m l]

theorem Fork.outer (h : Fork C T x y l m) (a : Away x y l m w) :
    lc T x l w = (T l w ^^ T x w) ∧ lc T x m w = (T m w ^^ T x w) ∧
    opp T x y l m l w = T m w ∧ opp T x y l m m w = T l w := by
  simp [lc,opp,h.toFour.right.1,h.toFour.right.2,a.fixed,h.xl,h.xm,h.yl,h.ym,
    Ne.symm a.2.2.1,Ne.symm a.2.2.2]

theorem Fork.paired (h : Fork C T x y l m) (g : Simple T)
    (wl : w ≠ l) (wm : w ≠ m) :
    lc T x l w ≠ opp T x y l m l w ↔ lc T x m w ≠ opp T x y l m m w := by
  by_cases u : w = x
  · rw [u,(g.lc_simple _).symm l x,(g.lc_simple _).symm m x,
      (opp_simple g x y l m).symm l x,(opp_simple g x y l m).symm m x]
    obtain ⟨a,b,c,d,_⟩ := h.centers g
    rw [a,b,c,d]
  by_cases v : w = y
  · rw [v,(g.lc_simple _).symm l y,(g.lc_simple _).symm m y,
      (opp_simple g x y l m).symm l y,(opp_simple g x y l m).symm m y]
    obtain ⟨_,_,_,_,a,b,c,d⟩ := h.centers g
    rw [a,b,c,d]
  obtain ⟨a,b,c,d⟩ := h.outer ⟨u,v,wl,wm⟩
  rw [a,b,c,d]
  have arg (p q r : Bool) (e : (p ^^ r) = q) : (q ^^ r) = p := by
    rw [←e,Bool.xor_assoc]; simp
  exact ⟨fun z t => z (arg _ _ _ t), fun z t => z (arg _ _ _ t)⟩

theorem Fork.outside_edges (h : Fork C T x y l m) (g : Simple T) {i j : W}
    (il : i ≠ l) (im : i ≠ m) (jl : j ≠ l) (jm : j ≠ m) :
    lc T x i j = opp T x y l m i j := by
  have edge (t : W) (tl : t ≠ l) (tm : t ≠ m) :
      T x t = T y (PairSwap x y l m t) := by
    by_cases u : t = x
    · rw [u,h.toFour.left.1,g.diag,g.diag]
    by_cases v : t = y
    · rw [v,h.toFour.left.2,g.symm]
    have a : Away x y l m t := ⟨u,v,tl,tm⟩
    rw [a.fixed,h.tail a]
  have edge' (t : W) (tl : t ≠ l) (tm : t ≠ m) :
      T y t = T x (PairSwap x y l m t) := by
    by_cases u : t = x
    · rw [u,h.toFour.left.1,g.symm]
    by_cases v : t = y
    · rw [v,h.toFour.left.2,g.diag,g.diag]
    have a : Away x y l m t := ⟨u,v,tl,tm⟩
    rw [a.fixed,h.tail a]
  have e : T i j = T (PairSwap x y l m i) (PairSwap x y l m j) := by
    by_cases u : i = x
    · rw [u,h.toFour.left.1,edge j jl jm]
    by_cases v : i = y
    · rw [v,h.toFour.left.2,edge' j jl jm]
    have a : Away x y l m i := ⟨u,v,il,im⟩
    by_cases s : j = x
    · rw [s,h.toFour.left.1,g.symm i x,edge i il im,g.symm y]
    by_cases t : j = y
    · rw [t,h.toFour.left.2,g.symm i y,edge' i il im,g.symm x]
    have b : Away x y l m j := ⟨s,t,jl,jm⟩
    rw [a.fixed,b.fixed]
  simp only [opp,lc,e,edge i il im,edge j jl jm,(PairSwap x y l m).injective.ne_iff]

variable [Fintype W]

theorem Fork.even (h : Fork C T x y l m) (g : Simple T)
    (p : W → Bool) (d : p l ≠ p m)
    (s : signature (lc T x) p = signature (opp T x y l m) p) :
    changes (lc T x) (opp T x y l m) l % 2 = 0 := by
  let A := lc T x
  let B := opp T x y l m
  have a : Simple A := g.lc_simple _
  have b : Simple B := opp_simple g _ _ _ _
  apply even_except _ _ p s h.lm d
  · intro i il im
    have t : A i l ≠ B i l ↔ A i m ≠ B i m := by
      rw [a.symm i l,b.symm i l,a.symm i m,b.symm i m]
      exact h.paired g il im
    have u (j : W) (jl : j ≠ l) (jm : j ≠ m) : A i j = B i j := h.outside_edges g il im jl jm
    by_cases q : A i l ≠ B i l
    · have z : Finset.univ.filter (fun j => A i j ≠ B i j) = {l,m} := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
        exact ⟨fun v => or_iff_not_imp_left.mpr (fun jl => Classical.byContradiction fun jm => v (u j jl jm)),
          fun v => v.elim (fun e => e.symm ▸ q) (fun e => e.symm ▸ t.mp q)⟩
      change changes A B i % 2 = 0
      simp [changes,z,h.lm]
    have z : Finset.univ.filter (fun j => A i j ≠ B i j) = ∅ := by
      ext j
      by_cases jl : j = l
      · simp [jl,q]
      by_cases jm : j = m
      · simp [jm,t.not.mp q]
      simp [u j jl jm]
    change changes A B i % 2 = 0
    simp [changes,z]
  change changes A B l = changes A B m
  have t (i : W) : (A l i ≠ B l i) = (A m (Equiv.swap l m i) ≠ B m (Equiv.swap l m i)) := by
    by_cases il : i = l
    · simp [il,a.diag,b.diag]
    by_cases im : i = m
    · simp [im,a.symm m l,b.symm m l]
    rw [Equiv.swap_apply_of_ne_of_ne il im]
    exact propext (h.paired g il im)
  have w := Equiv.sum_comp (Equiv.swap l m)
    (fun i => if A m i ≠ B m i then 1 else 0)
  simp only [←t,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at w
  exact w

end LC.ZM

/-! ## ZMConstraints -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {C : W → Col V} {T : Graph W} {x y l m w : W}

omit [Fintype W] in
theorem Fork.separated (h : Fork C T x y l m) :
    pivotColors C T x l ≠ pivotColors C T x m := by
  have u : C l ≠ C m := by
    intro e
    exact moved h.nz (C l) (h.both.1.trans e.symm)
  simpa [pivotColors,h.xl,h.xm,(inj (C x)).eq_iff] using u

theorem forced_partner (k : Fintype.card W ≤ 5) (s : Finset W)
    (ev : s.card % 2 = 0) (lout : l ∉ s) (xin : x ∈ s) (min : m ∈ s)
    (e : Four x y l m) (wi : Away x y l m w) : w ∈ s ↔ y ∈ s := by
  have upper (z : W) (zl : z ≠ l) (out : z ∉ s) : s.card ≤ 3 := by
    have t := Finset.card_le_univ (insert z (insert l s))
    simp [zl,lout,out] at t
    omega
  have lower (z : W) (zx : z ≠ x) (zm : z ≠ m) (mem : z ∈ s) : 4 ≤ s.card := by
    have t : ({z,x,m} : Finset W) ⊆ s := by
      intro i it
      simp only [Finset.mem_insert,Finset.mem_singleton] at it
      rcases it with rfl|rfl|rfl <;> assumption
    have c := Finset.card_le_card t
    simp [zx,zm,Ne.symm e.mx] at c
    omega
  constructor
  · intro win
    by_contra out
    have p := upper y (Ne.symm e.ly) out
    have q := lower w wi.1 wi.2.2.2 win
    omega
  intro yin
  by_contra out
  have p := upper w wi.2.2.1 out
  have q := lower y (Ne.symm e.xy) (Ne.symm e.my) yin
  omega

theorem Fork.parity (h : Fork C T x y l m) (g : Simple T)
    (k : Fintype.card W ≤ 5) (p : W → Bool) (d : p l ≠ p m)
    (s : signature (lc T x) p = signature (opp T x y l m) p)
    (wi : Away x y l m w) :
    ((T l w ^^ T x w) ≠ T m w ↔ T x y = false) := by
  let D := Finset.univ.filter (fun u => lc T x l u ≠ opp T x y l m l u)
  have t : l ∉ D := by simp [D,(opp_simple g x y l m).diag,(g.lc_simple x).diag]
  have u : m ∈ D := by
    obtain ⟨j,b⟩ := h.inner g
    simp [D,j,b]
  obtain ⟨x1,_,x2,_,y1,_,y2,_⟩ := h.centers g
  have v : x ∈ D := by
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,(g.lc_simple x).symm l x,
      (opp_simple g x y l m).symm l x,x1,x2]
    simp
  obtain ⟨a,_,b,_⟩ := h.outer wi
  have eq := forced_partner k D (h.even g p d s) t v u h.toFour wi
  simpa only [D,Finset.mem_filter,Finset.mem_univ,true_and,a,b,(g.lc_simple x).symm l y,
    (opp_simple g x y l m).symm l y,y1,y2,ne_eq,Bool.not_eq_true] using eq

theorem Fork.need_tail [Fintype V] (h : Fork C T x y l m) (g : Simple T)
    (xy : T x y = false)
    (act : freq (pivotColors C T y) nilC ≠ freq C nilC) :
    ∃ w, Away x y l m w ∧ T x w = true ∧ (C w = nilC ∨ C w = C x) := by
  classical
  by_contra bad
  apply act
  unfold freq
  apply Finset.sum_congr rfl
  intro i _
  cases t : T y i
  · simp [pivotColors,t]
  have ix : i ≠ x := by intro e; rw [e,g.symm,xy] at t; contradiction
  have iy : i ≠ y := by intro e; rw [e,g.diag] at t; contradiction
  have il : i ≠ l := by intro e; rw [e,h.yl] at t; contradiction
  have im : i ≠ m := by intro e; rw [e,h.ym] at t; contradiction
  have wi : Away x y l m i := ⟨ix,iy,il,im⟩
  have n₀ : C i ≠ nilC := fun u => bad ⟨i,wi,(h.tail wi).trans t,.inl u⟩
  have n₁ : C x ≠ C i := fun u => bad ⟨i,wi,(h.tail wi).trans t,.inr u.symm⟩
  simp [pivotColors,t,←h.eq,zero_sum,n₀,n₁]

variable [Fintype V] [DecidableEq V] {K : Graph V} {R : V → Bool} {e : Frame R W}

theorem Fork.signature_row (g : Simple K)
    (d : Deck R (lc K (e x)) (lc K (e y)))
    (h : Fork (palette e K) (part e K) x y l m) :
    ∃ p : W → Bool, p l ≠ p m ∧
      signature (lc (part e K) x) p = signature (opp (part e K) x y l m) p := by
  let q := PairSwap x y l m
  have aa : Agree e (q.trans e) (lc K (e x)) (lc K (e y)) := by
    apply align_cols
    intro i
    rw [palette_pivot g,palette_pivot g,h.aligned]
    rfl
  have sep : palette e (lc K (e x)) l ≠ palette e (lc K (e x)) m := by
    rw [palette_pivot g]
    exact h.separated
  obtain ⟨i,ii⟩ := Function.ne_iff.mp sep
  have ri : R i = true := by
    by_contra r
    have u := Bool.not_eq_true _ |>.mp r
    simp [palette,col,u] at ii
  refine ⟨row e (lc K (e x)) i,by simpa [palette,col,row,ri] using ii,?_⟩
  have s := signature_eq (g.lc_simple _) (g.lc_simple _) d aa i ri
  have px : part e (lc K (e x)) = lc (part e K) x := part_eq _ _ _
  have py : part (q.trans e) (lc K (e y)) = opp (part e K) x y l m := by
    funext i j
    change part e (lc K (e y)) (q i) (q j) = _
    rw [part_eq]
    rfl
  rwa [px,py] at s

end LC.ZM

/-! ## ZMShape -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W]
variable {C : W → Col V} {T A B : Graph W} {x y l m w : W} {t : Bool}

structure Base (A B : Graph W) (x y l m : W) (t : Bool) : Prop extends Four x y l m where
  a : Simple A
  b : Simple B
  ax : A x y = t
  bx : B x y = t
  al : A x l = true
  am : A x m = true
  bl : B x l = false
  bm : B x m = false
  cl : A y l = t
  cm : A y m = t
  dl : B y l = true
  dm : B y m = true
  lmflip : A l m = !B l m

theorem Fork.base (h : Fork C T x y l m) (g : Simple T) :
    Base (lc T x) (opp T x y l m) x y l m (T x y) := by
  obtain ⟨al,am,bl,bm,cl,cm,dl,dm⟩ := h.centers g
  obtain ⟨ae,be⟩ := h.inner g
  exact ⟨h.toFour,g.lc_simple _,opp_simple g _ _ _ _,keep g _ _,
    by simp [opp,h.toFour.left.1,h.toFour.left.2,keep g,g.symm y x],
    al,am,bl,bm,cl,cm,dl,dm,by rw [ae,be]⟩

def Pattern (x y l m : W) (t : Bool) (p : W → Bool) :=
  p x = (p l ^^ p m) ∧ p y = (p x && !t)

theorem Fork.pattern (h : Fork C T x y l m) (g : Simple T) (i : V) :
    Pattern x y l m (T x y) (fun t => pivotColors C T x t i) := by
  have d : C x = addC (C m) (C l) := by rw [←h.both.1,assoc,dup,zz]
  constructor
  · simp only [pivotColors,g.diag,h.xl,h.xm,h.both.1,h.both.2,
      Bool.false_eq_true,if_false,if_true]
    exact congrFun d _
  cases t : T x y <;> simp [pivotColors,g.diag,t,←h.eq,nilC]

structure Tail (A B : Graph W) (x y l m w : W) (t : Bool) : Prop where
  away : Away x y l m w
  same : A x w = B x w
  axw : A y w = (A x w && !t)
  bxw : B y w = (A x w && !t)
  on : t = true → A l w = B l w ∧ A m w = B m w ∧ A x w = (A l w ^^ A m w)
  off : t = false → A x w = true ∧ A l w = !B l w ∧ A m w = !B l w ∧ B m w = B l w

variable [Fintype W]

theorem Fork.tail_shape (h : Fork C T x y l m) (g : Simple T)
    (k : Fintype.card W ≤ 5) (p : W → Bool) (d : p l ≠ p m)
    (s : signature (lc T x) p = signature (opp T x y l m) p)
    (wi : Away x y l m w) (need : T x y = false → T x w = true) :
    Tail (lc T x) (opp T x y l m) x y l m w (T x y) := by
  have f := h.tail wi
  obtain ⟨a,b,c,j⟩ := h.outer wi
  have pr := h.parity g k p d s wi
  refine ⟨wi,?_,?_,?_,?_,?_⟩
  · simp [opp,h.toFour.left.1,wi.fixed,keep g,f]
  · cases u : T x y <;> simp [lc,g.diag,u,Ne.symm wi.2.1,f]
  · cases u : T x y <;>
      simp [opp,h.toFour.left.2,wi.fixed,lc,g.diag,u,Ne.symm wi.1,f,g.symm y x]
  · intro t
    have q : (T l w ^^ T x w) = T m w := by
      by_contra u
      rw [t] at pr
      exact Bool.noConfusion (pr.mp u)
    rw [a,b,c,j]
    refine ⟨q,?_,?_⟩
    · rw [←q,Bool.xor_assoc]; simp
    rw [keep g,q,←Bool.xor_assoc]
    have u : (T m w ^^ T m w) = false := by simp
    rw [u]
    simp
  intro t
  have u := need t
  have r := pr.mpr t
  rw [u,Bool.xor_true] at r
  have v : T l w = T m w := by simpa using Bool.eq_not_of_ne r
  rw [keep g,a,b,c,j,u,v]; simp

def MassTest (A B : Graph W) (P : (W → Bool) → Prop) :=
  ∀ F : ℕ → ℕ, ∀ a : ℕ,
    (∀ p, P p → F (mass (flip A p)) ≥ F (mass (flip B p)) + a) →
    2*a + ∑ i, F (mass (lc A i)) ≤ ∑ i, F (mass (lc B i))

variable [Fintype V] [DecidableEq V]
variable {K : Graph V} {R : V → Bool} {e : Frame R W}

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
theorem obs_mass (F : ℕ → ℕ) :
    Obs (fun (_ : W → Col V) T => F (mass T)) := by
  rintro b c T U ⟨p,_,q⟩
  apply congrArg F
  have eq (i : W) : deg T i = deg U (p i) := wt_eq p (q i)
  simp only [mass,eq]
  exact Equiv.sum_comp p _

theorem fork_mass (g : Simple K) (r : 2 ≤ wt R)
    (d : Deck R (lc K (e x)) (lc K (e y)))
    (h : Fork (palette e K) (part e K) x y l m) (P : (W → Bool) → Prop)
    (p : ∀ i : V, P (fun j => pivotColors (palette e K) (part e K) x j i)) :
    MassTest (lc (part e K) x) (opp (part e K) x y l m) P ∧
    MassTest (opp (part e K) x y l m) (lc (part e K) x) P := by
  let q := PairSwap x y l m
  have aa : Agree e (q.trans e) (lc K (e x)) (lc K (e y)) := by
    apply align_cols
    intro i
    rw [palette_pivot g,palette_pivot g,h.aligned]
    rfl
  have px : part e (lc K (e x)) = lc (part e K) x := part_eq _ _ _
  have py : part (q.trans e) (lc K (e y)) = opp (part e K) x y l m := by
    funext i j
    change part e (lc K (e y)) (q i) (q j) = _
    rw [part_eq]
    rfl
  have eq (F : ℕ → ℕ) := score_agree (g.lc_simple _) (g.lc_simple _) d aa _
    (obs_mass (V:=V) (W:=W) F)
  simp only [Score,px,py,palette_pivot g] at eq
  have count : 2 ≤ Fintype.card (Named R) := by
    have dd (x : V) : (R x).toNat = if R x then 1 else 0 := by cases R x <;> rfl
    simpa only [Named,Fintype.card_subtype,wt,dd,←Finset.sum_filter,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.mul_one] using r
  constructor <;> intro F a cmp
  all_goals
    have sub := Finset.sum_le_sum (s := Finset.univ)
      (fun j (_ : j ∈ (Finset.univ : Finset (Named R))) => cmp _ (p j))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sub
    have mul : 2 * a ≤ Fintype.card (Named R) * a := Nat.mul_le_mul_right _ count
    have := eq F
    omega

end LC.ZM

/-! ## ZMCounts -/
namespace LC.ZM
variable {W : Type} [DecidableEq W] [Fintype W]
variable {T A B : Graph W} {x y l m w : W} {t : Bool}

def LastFree (x y l m : W) := ∀ w, ¬Away x y l m w

omit [DecidableEq W] in
theorem sum4 (h : Four x y l m) (n : LastFree x y l m) (f : W → ℕ) :
    ∑ i, f i = f x + (f y + (f l + f m)) := by
  classical
  have eq : (Finset.univ : Finset W) = {x,y,l,m} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_contra bad
    exact n i (by simp only [not_or] at bad; exact bad)
  rw [eq]
  simp [h.xy,Ne.symm h.lx,Ne.symm h.mx,Ne.symm h.ly,Ne.symm h.my,h.lm]

theorem sum5 (h : Four x y l m) (r : Away x y l m w) (k : Fintype.card W ≤ 5) (f : W → ℕ) :
    ∑ i, f i = f x + (f y + (f l + (f m + f w))) := by
  have eq : (Finset.univ : Finset W) = {x,y,l,m,w} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_contra bad
    simp only [not_or] at bad
    exact bad.2.2.2.2 (no_six k x y l m h.xy h.lx.symm h.mx.symm h.ly.symm h.my.symm h.lm
      r.1 r.2.1 r.2.2.1 r.2.2.2 bad.1 bad.2.1 bad.2.2.1 bad.2.2.2.1)
  rw [eq]
  simp [h.xy,h.lx.symm,h.mx.symm,h.ly.symm,h.my.symm,h.lm,
    r.1.symm,r.2.1.symm,r.2.2.1.symm,r.2.2.2.symm]

omit [DecidableEq W] in
theorem mass4 (h : Four x y l m) (n : LastFree x y l m) (g : Simple T) :
    mass T = 2 * ((T x y).toNat + (T x l).toNat + (T x m).toNat +
      (T y l).toNat + (T y m).toNat + (T l m).toNat) := by
  simp only [mass,deg,wt,sum4 h n,g.diag,g.symm y x,g.symm l x,g.symm m x,
    g.symm l y,g.symm m y,g.symm m l,Bool.toNat_false]
  omega

theorem mass5 (h : Four x y l m) (r : Away x y l m w) (k : Fintype.card W ≤ 5) (g : Simple T) :
    mass T = 2 * ((T x y).toNat + (T x l).toNat + (T x m).toNat +
      (T y l).toNat + (T y m).toNat + (T l m).toNat + (T x w).toNat +
      (T y w).toNat + (T l w).toNat + (T m w).toNat) := by
  simp only [mass,deg,wt,sum5 h r k,g.diag,g.symm y x,g.symm l x,g.symm m x,
    g.symm l y,g.symm m y,g.symm m l,g.symm w x,g.symm w y,g.symm w l,g.symm w m,
    Bool.toNat_false]
  omega

omit [Fintype W] in
theorem flip_simple (g : Simple T) (p : W → Bool) : Simple (flip T p) := by
  constructor
  · intro x; simp [flip,g.diag]
  intro x y
  by_cases t : x = y
  · subst x; rfl
  simp [flip,g.symm x y,t,Ne.symm t,Bool.and_comm]

omit [DecidableEq W] in
theorem Base.orient4 (s : Base A B x y l m true)
    (n : LastFree x y l m) (p : W → Bool) (u : Pattern x y l m true p)
    (d : p l ≠ p m) (q : signature A p = signature B p) : B l m = false := by
  obtain ⟨px,py⟩ := u
  have e := Bool.eq_not_of_ne d
  by_contra bad
  have bad' : B l m = true := by simpa using bad
  cases t : p m <;>
    simp [signature,wt,change,sum4 s.toFour n,py,px,e,t,s.a.diag,s.b.diag,
      s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,bad'] at q

theorem Base.impossible4 (s : Base A B x y l m true)
    (n : LastFree x y l m) (b : B l m = false)
    (h : MassTest A B (Pattern x y l m true)) : False := by
  let F := fun j : ℕ => if 10 ≤ j then 1 else 0
  have q (p : W → Bool) (u : Pattern x y l m true p) :
      F (mass (flip A p)) ≥ F (mass (flip B p)) + 1 := by
    rw [mass4 s.toFour n (flip_simple s.a p),mass4 s.toFour n (flip_simple s.b p)]
    obtain ⟨px,py⟩ := u
    cases i : p l <;> cases j : p m <;>
      simp [F,flip,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
        py,px,i,j,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,b]
  have t := h F 1 q
  have u (i : W) := mass4 s.toFour n (s.a.lc_simple i)
  have v (i : W) := mass4 s.toFour n (s.b.lc_simple i)
  simp [F,sum4 s.toFour n,u,v,lc,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
    s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
    s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
    s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,b] at t

end LC.ZM

/-! ## ZMOn -/
namespace LC.ZM
variable {W : Type} [DecidableEq W] [Fintype W]
variable {A B : Graph W} {x y l m w : W} {t : Bool}

set_option maxHeartbeats 1800000

omit [DecidableEq W] in
theorem Base.orient5 (s : Base A B x y l m true)
    (r : Tail A B x y l m w true) (k : Fintype.card W ≤ 5)
    (p : W → Bool) (u : Pattern x y l m true p)
    (d : p l ≠ p m) (q : signature A p = signature B p) : B l m = false := by
  classical
  obtain ⟨px,py⟩ := u
  obtain ⟨a,b,_⟩ := r.on rfl
  have e := Bool.eq_not_of_ne d
  by_contra bad
  have bad' : B l m = true := by simpa using bad
  cases t : p m <;>
    simp [signature,wt,change,sum5 s.toFour r.away k,py,px,e,t,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,
      s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,a,b,bad'] at q <;> omega

theorem Base.isolated (s : Base A B x y l m true)
    (r : Tail A B x y l m w true) (k : Fintype.card W ≤ 5) (b : B l m = false)
    (h : MassTest A B (Pattern x y l m true))
    (ul : A l w = false) (um : A m w = false) : False := by
  obtain ⟨a,c,j⟩ := r.on rfl
  have q (p : W → Bool) (u : Pattern x y l m true p) :
      mass (flip A p) ≥ mass (flip B p) + 2 := by
    rw [mass5 s.toFour r.away k (flip_simple s.a p),mass5 s.toFour r.away k (flip_simple s.b p)]
    obtain ⟨px,py⟩ := u
    cases i : p l <;> cases z : p m <;>
      simp [flip,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
        py,px,i,z,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,b,j,←a,←c,ul,um] <;> omega
  have t := h id 2 q
  have u (i : W) := mass5 s.toFour r.away k (s.a.lc_simple i)
  have v (i : W) := mass5 s.toFour r.away k (s.b.lc_simple i)
  simp [sum5 s.toFour r.away k,id,u,v,lc,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,
      s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,b,j,←a,←c,ul,um] at t

theorem Base.attached (s : Base A B x y l m true)
    (r : Tail A B x y l m w true) (k : Fintype.card W ≤ 5) (b : B l m = false)
    (h : MassTest A B (Pattern x y l m true))
    (u : A l w = true ∨ A m w = true) : False := by
  let F := fun j : ℕ => if j = 14 then 1 else 0
  obtain ⟨a,c,j⟩ := r.on rfl
  have ty : (A l w = true ∧ A m w = false) ∨
      (A l w = false ∧ A m w = true) ∨ (A l w = true ∧ A m w = true) := by
    by_cases ll : A l w = true
    · by_cases mm : A m w = true
      · exact .inr (.inr ⟨ll,mm⟩)
      exact .inl ⟨ll,by simpa using mm⟩
    exact .inr (.inl ⟨by simpa using ll,u.resolve_left ll⟩)
  have cap : (A x w).toNat + (B l w).toNat + (B m w).toNat = 2 := by
    rcases ty with ⟨ul,um⟩|⟨ul,um⟩|⟨ul,um⟩ <;> simp [j,←a,←c,ul,um]
  have q (p : W → Bool) (z : Pattern x y l m true p) :
      F (mass (flip A p)) ≥ F (mass (flip B p)) + 0 := by
    suffices mass (flip B p) ≠ 14 by simp [F,this]
    rw [mass5 s.toFour r.away k (flip_simple s.b p)]
    obtain ⟨px,py⟩ := z
    cases i : p l <;> cases o : p m <;> cases pw : p w <;>
      simp [flip,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
        py,px,i,o,pw,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,b]
    all_goals
      first | omega | (have aux (t : Bool) : (!t).toNat + t.toNat = 1 := by cases t <;> rfl
                       have a1 := aux (A x w)
                       have a2 := aux (B l w)
                       have a3 := aux (B m w)
                       omega)
  have t := h F 0 q
  have f (i : W) := mass5 s.toFour r.away k (s.a.lc_simple i)
  have v (i : W) := mass5 s.toFour r.away k (s.b.lc_simple i)
  rcases ty with ⟨ul,um⟩|⟨ul,um⟩|⟨ul,um⟩ <;>
    simp [sum5 s.toFour r.away k,F,f,v,lc,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,
      s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,b,j,←a,←c,ul,um] at t

end LC.ZM

/-! ## ZMOff -/
namespace LC.ZM
variable {W : Type} [DecidableEq W] [Fintype W]
variable {A B : Graph W} {x y l m w : W}
set_option maxHeartbeats 1800000

def OffPattern (x y l m w : W) (z : Bool) (p : W → Bool) :=
  Pattern x y l m false p ∧ p w = (p x && z)

omit [Fintype W] [DecidableEq W] in
theorem OffPattern.rev {p : W → Bool} {z : Bool} (u : OffPattern x y l m w z p) :
    OffPattern y x l m w z p := by
  obtain ⟨⟨px,py⟩,pw⟩ := u
  simp [OffPattern,Pattern,py,px,pw]

omit [Fintype W] [DecidableEq W] in
theorem Base.rev (s : Base A B x y l m false) :
    Base B A y x l m false := by
  refine ⟨⟨s.xy.symm,s.ly,s.lx,s.my,s.mx,s.lm⟩,s.b,s.a,?_,?_,
    s.dl,s.dm,s.cl,s.cm,s.bl,s.bm,s.al,s.am,?_⟩
  · rw [s.b.symm,s.bx]
  · rw [s.a.symm,s.ax]
  rw [s.lmflip,Bool.not_not]

omit [Fintype W] [DecidableEq W] in
theorem Tail.rev (r : Tail A B x y l m w false) :
    Tail B A y x l m w false := by
  obtain ⟨wx,wy,wl,wm⟩ := r.away
  obtain ⟨ax,al,am,bm⟩ := r.off rfl
  refine ⟨⟨wy,wx,wl,wm⟩,?_,?_,?_,by simp,?_⟩
  · rw [r.axw,r.bxw]
  · simp [r.bxw,←r.same,ax]
  · simp [r.bxw,ax]
  simp [r.bxw,ax,al,am,bm]

omit [DecidableEq W] in
theorem Base.off_orient (s : Base A B x y l m false)
    (r : Tail A B x y l m w false) (k : Fintype.card W ≤ 5) {z : Bool}
    (p : W → Bool) (u : OffPattern x y l m w z p)
    (d : p l ≠ p m) (q : signature A p = signature B p) (n : B l m = false) :
    B l w = !z := by
  classical
  obtain ⟨⟨px,py⟩,pw⟩ := u
  obtain ⟨a,b,c,j⟩ := r.off rfl
  have e := Bool.eq_not_of_ne d
  by_contra bad
  have eq : B l w = z := by simpa using Bool.eq_not_of_ne bad
  cases sign : z <;> cases t : p m <;>
    simp [signature,wt,change,sum5 s.toFour r.away k,pw,py,px,e,t,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,
      s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,eq,n,sign,a,b,c,j] at q

theorem Base.triangle (s : Base A B x y l m false)
    (r : Tail A B x y l m w false) (k : Fintype.card W ≤ 5)
    (n : B l m = false) (u : B l w = false)
    (h : MassTest A B (OffPattern x y l m w true)) : False := by
  obtain ⟨a,b,c,j⟩ := r.off rfl
  have q (p : W → Bool) (v : OffPattern x y l m w true p) :
      mass (flip A p) ≥ mass (flip B p) + 2 := by
    rw [mass5 s.toFour r.away k (flip_simple s.a p),mass5 s.toFour r.away k (flip_simple s.b p)]
    obtain ⟨⟨px,py⟩,pw⟩ := v
    cases i : p l <;> cases o : p m <;>
      simp [flip,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,pw,py,px,i,o,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,n,u,a,b,c,j]
  have t := h id 2 q
  have f (i : W) := mass5 s.toFour r.away k (s.a.lc_simple i)
  have v (i : W) := mass5 s.toFour r.away k (s.b.lc_simple i)
  simp [sum5 s.toFour r.away k,id,f,v,lc,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,n,u,a,b,c,j] at t

theorem Base.opposite (s : Base A B x y l m false)
    (r : Tail A B x y l m w false) (k : Fintype.card W ≤ 5)
    (n : B l m = false) (u : B l w = true)
    (h : MassTest B A (OffPattern x y l m w false)) : False := by
  obtain ⟨a,b,c,j⟩ := r.off rfl
  have q (p : W → Bool) (v : OffPattern x y l m w false p) :
      mass (flip B p) ≥ mass (flip A p) + 2 := by
    rw [mass5 s.toFour r.away k (flip_simple s.a p),mass5 s.toFour r.away k (flip_simple s.b p)]
    obtain ⟨⟨px,py⟩,pw⟩ := v
    cases i : p l <;> cases o : p m <;>
      simp [flip,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,pw,py,px,i,o,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,n,u,a,b,c,j]
  have t := h id 2 q
  have f (i : W) := mass5 s.toFour r.away k (s.a.lc_simple i)
  have v (i : W) := mass5 s.toFour r.away k (s.b.lc_simple i)
  simp [sum5 s.toFour r.away k,id,f,v,lc,s.xy,s.lx.symm,s.mx.symm,s.ly.symm,s.my.symm,s.lm,
      r.away.1.symm,r.away.2.1.symm,r.away.2.2.1.symm,r.away.2.2.2.symm,
      s.a.diag,s.a.symm y x,s.a.symm l x,s.a.symm m x,s.a.symm l y,s.a.symm m y,s.a.symm m l,
      s.b.diag,s.b.symm y x,s.b.symm l x,s.b.symm m x,s.b.symm l y,s.b.symm m y,s.b.symm m l,
      s.a.symm w x,s.a.symm w y,s.a.symm w l,s.a.symm w m,
      s.b.symm w x,s.b.symm w y,s.b.symm w l,s.b.symm w m,s.ax,s.bx,s.al,s.am,s.bl,s.bm,s.cl,s.cm,s.dl,s.dm,s.lmflip,r.axw,r.bxw,←r.same,n,u,a,b,c,j] at t

theorem Base.off_false (s : Base A B x y l m false)
    (r : Tail A B x y l m w false) (k : Fintype.card W ≤ 5) {z : Bool}
    (p : W → Bool) (u : OffPattern x y l m w z p)
    (d : p l ≠ p m) (q : signature A p = signature B p) (n : B l m = false)
    (h : MassTest A B (OffPattern x y l m w z))
    (h' : MassTest B A (OffPattern x y l m w z)) : False := by
  have o := s.off_orient r k _ u d q n
  cases z
  · exact s.opposite r k n o h'
  exact s.triangle r k n o h

theorem Base.off_impossible (s : Base A B x y l m false)
    (r : Tail A B x y l m w false) (k : Fintype.card W ≤ 5) {z : Bool}
    (p : W → Bool) (u : OffPattern x y l m w z p)
    (d : p l ≠ p m) (q : signature A p = signature B p)
    (h : MassTest A B (OffPattern x y l m w z))
    (h' : MassTest B A (OffPattern x y l m w z)) : False := by
  by_cases n : B l m = false
  · exact s.off_false r k _ u d q n h h'
  have na : A l m = false := by rw [s.lmflip]; simpa using n
  apply s.rev.off_false r.rev k _ u.rev d q.symm na
  · exact fun F i e => h' F i (fun p hp => e p hp.rev)
  exact fun F i e => h F i (fun p hp => e p hp.rev)

end LC.ZM

/-! ## ZMClose -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W] [Fintype V] [DecidableEq V]
variable {x y l m : W} {G H K : Graph V} {R : V → Bool} {e f : Frame R W}

theorem Fork.proj (g : Simple K)
    (d : Deck R (lc K (e x)) (lc K (e y)))
    (h : Fork (palette e K) (part e K) x y l m) :
    ∃ p : W → Bool, (∃ i, p = fun j => pivotColors (palette e K) (part e K) x j i) ∧
      p l ≠ p m ∧
      signature (lc (part e K) x) p = signature (opp (part e K) x y l m) p := by
  let q := PairSwap x y l m
  have aa : Agree e (q.trans e) (lc K (e x)) (lc K (e y)) := by
    apply align_cols
    intro i
    rw [palette_pivot g,palette_pivot g,h.aligned]
    rfl
  have sep : palette e (lc K (e x)) l ≠ palette e (lc K (e x)) m := by
    rw [palette_pivot g]
    exact h.separated
  obtain ⟨i,ii⟩ := Function.ne_iff.mp sep
  have ri : R i = true := by
    by_contra r
    have u := Bool.not_eq_true _ |>.mp r
    simp [palette,col,u] at ii
  refine ⟨row e (lc K (e x)) i,?_,by simpa [palette,col,row,ri] using ii,?_⟩
  · refine ⟨i,?_⟩
    funext j
    rw [←palette_pivot g]
    simp [palette,col,row,ri]
  have s := signature_eq (g.lc_simple _) (g.lc_simple _) d aa i ri
  have px : part e (lc K (e x)) = lc (part e K) x := part_eq _ _ _
  have py : part (q.trans e) (lc K (e y)) = opp (part e K) x y l m := by
    funext i j
    change part e (lc K (e y)) (q i) (q j) = _
    rw [part_eq]
    rfl
  rwa [px,py] at s


theorem impossible_fork (g : Simple K) (r : 2 ≤ wt R)
    (k : Fintype.card W ≤ 5) (t : Forked K e) : False := by
  obtain ⟨x,y,l,m,h,d,act⟩ := t
  have g' := g.part_simple e
  have core := h.base g'
  obtain ⟨p,⟨i,hp⟩,diff,sig⟩ := Fork.proj g d h
  have pat := h.pattern g' i
  rw [←hp] at pat
  cases adj : part e K x y
  · have moved := equal_frequency (g.lc_simple _) (g.lc_simple _) d r k e
    rw [moved,palette_pivot g] at act
    obtain ⟨w,wi,xw,cl⟩ := h.need_tail g' adj act
    have tail := h.tail_shape g' k p diff sig wi (fun _ => xw)
    rw [adj] at core tail pat
    have valid : ∃ z, ∀ j : V,
        OffPattern x y l m w z (fun u => pivotColors (palette e K) (part e K) x u j) := by
      rcases cl with zero|same
      · refine ⟨true,fun j => ⟨by simpa only [adj] using h.pattern g' j,?_⟩⟩
        simp [pivotColors,xw,zero,g'.diag]
      refine ⟨false,fun j => ⟨by simpa only [adj] using h.pattern g' j,?_⟩⟩
      simp [pivotColors,xw,same,nilC]
    obtain ⟨z,val⟩ := valid
    obtain ⟨right,left⟩ := fork_mass g r d h _ val
    have vv : OffPattern x y l m w z p := by rw [hp]; exact val i
    exact core.off_impossible tail k _ vv diff sig right left
  · rw [adj] at core pat
    have test := (fork_mass g r d h (Pattern x y l m true)
      (fun j => by simpa only [adj] using h.pattern g' j)).1
    by_cases last : LastFree x y l m
    · exact core.impossible4 last (core.orient4 last p pat diff sig) test
    have q : ∃ w, Away x y l m w := Classical.byContradiction fun u => last (not_exists.mp u)
    obtain ⟨w,wi⟩ := q
    have tail := h.tail_shape g' k p diff sig wi (fun n => by rw [adj] at n; contradiction)
    rw [adj] at tail
    have v := core.orient5 tail k p pat diff sig
    by_cases u : lc (part e K) x l w = true ∨ lc (part e K) x m w = true
    · exact core.attached tail k v test u
    exact core.isolated tail k v test (by simpa using (not_or.mp u).1)
      (by simpa using (not_or.mp u).2)

theorem matching_active (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H) {v : V}
    (m : Iso R (lc G (e x)) (lc H v))
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0) :
    Iso R G H ∨ ∃ z : W, (f z).val = v ∧
      Double (palette e G) (pivotColors (palette e G) (part e G) x) (palette e G x) (palette e G z)
      ∧ ∃ i j : V, i ≠ j ∧ palette e G x = oneCol i ∧ palette e G z = oneCol j := by
  rcases active_reduction g h d r k a m act with t|b|q
  · exact .inl t
  · exact (impossible_fork (g.lc_simple _) r k b).elim
  exact .inr q

theorem same_active (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H)
    (m : Iso R (lc G (e x)) (lc H (f y)))
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0)
    (same : palette e G x = palette f H y) : Iso R G H := by
  rcases matching_active g h d r k a m act with t|⟨z,eq,p,_⟩
  · exact t
  have zy : z = y := frame_inj f eq
  rw [←agree_cols a,←zy] at same
  exact (p.diff same).elim

end LC.ZM

/-! ## ZMCross -/
namespace LC.ZM
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable {G H K : Graph V} {R : V → Bool} {e f : Frame R W} {x y : W} {i j : V}

structure Cross (K : Graph V) (e : Frame R W) (x y : W) (i j : V) : Prop where
  g : Simple K
  marks : 2 ≤ wt R
  k : Fintype.card W ≤ 5
  xy : x ≠ y
  ij : i ≠ j
  a : palette e K x = oneCol i
  b : palette e K y = oneCol j
  d : Deck R (lc K (e x)) (lc K (e y))
  bad : ¬ Iso R (lc K (e x)) (lc K (e y))
  eq : freq (pivotColors (palette e K) (part e K) x) =
       freq (pivotColors (palette e K) (part e K) y)
  nz : delta (palette e K) (pivotColors (palette e K) (part e K) x) nilC ≠ 0

omit [DecidableEq W] in
theorem Cross.flip (u : Cross K e x y i j) : Cross K e y x j i := by
  refine ⟨u.g,u.marks,u.k,u.xy.symm,u.ij.symm,u.b,u.a,u.d.symm,fun t => u.bad t.symm,u.eq.symm,?_⟩
  simpa only [delta,cnt,u.eq] using u.nz

omit [Fintype W] [Fintype V] [DecidableEq W] in
theorem alpha_diff (ij : i ≠ j) : oneCol i ≠ oneCol j := by
  intro t
  have q := congrFun t i
  simp [oneCol,ij] at q

omit [DecidableEq W] in
theorem Cross.double (u : Cross K e x y i j) :
    Double (palette e K) (pivotColors (palette e K) (part e K) x)
      (palette e K x) (palette e K y) :=
  double_of_match (u.g.part_simple e) (u.g.part_simple e) u.eq u.nz
    (by rw [u.a,u.b]; exact alpha_diff u.ij)

omit [DecidableEq W] in
theorem Cross.ri (u : Cross K e x y i j) : R i = true := by
  have p := congrFun u.a i
  simp [palette,col,oneCol] at p
  exact p.1

theorem to_cross (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H)
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0)
    (bad : ¬Iso R G H) :
    ∃ y i j, Cross (lc G (e x)) e x y i j := by
  obtain ⟨σ,t⟩ := d
  have d₀ : Deck R G H := ⟨σ,t⟩
  obtain ⟨z,eq,u,i,j,ij,ai,bj⟩ :=
    (matching_active g h d₀ r k a (t (e x)) act).resolve_left bad
  have m := t (e x)
  rw [←eq] at m
  obtain ⟨p,mm⟩ := m
  obtain ⟨y,w,o⟩ := reverse_center e h mm (by simpa using (f z).property)
  let K := lc G (e x)
  have kg : Simple K := g.lc_simple _
  have l : lc K (e x) = G := twice g _
  have deck : Deck R (lc K (e x)) (lc K (e y)) := by
    rw [l]; exact post_iso d₀ o.symm
  have ay : palette e K y = oneCol j := by rw [inverse_color h mm w,←agree_cols a,bj]
  have ax : palette e K x = oneCol i := by rw [center_kept _ _ _ g,ai]
  have xy : x ≠ y := fun q => alpha_diff ij (ax.symm.trans ((congrArg _ q).trans ay))
  refine ⟨y,i,j,kg,r,k,xy,ij,ax,ay,deck,?_,?_,?_⟩
  · rw [l]; exact fun t => bad (merge_iso t o)
  · have fe := equal_frequency (kg.lc_simple _) (kg.lc_simple _) deck r k e
    rwa [palette_pivot kg,palette_pivot kg] at fe
  · change delta (palette e K) (pivotColors (palette e K) (part e K) x) nilC ≠ 0
    rw [←palette_pivot kg,l]
    unfold K
    rw [palette_pivot g]
    unfold delta at *
    omega

omit [DecidableEq W] in
theorem signature_rows (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (e : Frame R W)
    (ri : R i = true) :
    signature (part e G) (row e G i) = signature (part e H) (row e H i) := by
  have k' : wt (fun x => !R x) ≤ 5 := by rw [←card_free,←Fintype.card_congr e]; exact k
  obtain ⟨f,t⟩ := align_frame g h d r k' e
  have b := signature_eq g h d t i ri
  rw [b,t i ri]
  unfold signature
  let p := f.trans e.symm
  have ee (u : W) : e (p u) = f u := by simp [p]
  have uu (u : W) : wt (change (part f H) (row f H i) u) =
      wt (change (part e H) (row e H i) (p u)) := by
    apply wt_eq p
    intro v
    simp [change,row,part,ee]
  simp only [uu]
  exact Equiv.sum_comp p (fun x => wt (change (part e H) (row e H i) x))

theorem Cross.signature_i (u : Cross K e x y i j) :
    signature (lc (part e K) x) (change (part e K) (row e K i) x) =
    signature (lc (part e K) y) (row e K i) := by
  have by' : row e K i y = false := by
    have p := congrFun u.b i
    simpa [palette,col,u.ri,oneCol,u.ij,row] using p
  have q : change (part e K) (row e K i) y = row e K i := by
    funext z; simp [change,by']
  have s := signature_rows (u.g.lc_simple _) (u.g.lc_simple _) u.d u.marks u.k e u.ri
  rw [part_eq,part_eq,row_eq u.g u.ri,row_eq u.g u.ri,q] at s
  exact s

theorem Cross.active_double (u : Cross K e x y i j) {z : W}
    (act : delta (palette e (lc K (e x)))
      (pivotColors (palette e (lc K (e x))) (part e (lc K (e x))) z) nilC ≠ 0) :
    ∃ b, Double (palette e (lc K (e x)))
      (pivotColors (palette e (lc K (e x))) (part e (lc K (e x))) z)
      (palette e (lc K (e x)) z) b ∧ ∃ j, palette e (lc K (e x)) z = oneCol j := by
  have k' : wt (fun x => !R x) ≤ 5 := by rw [←card_free,←Fintype.card_congr e]; exact u.k
  obtain ⟨f,t⟩ := align_frame (u.g.lc_simple _) (u.g.lc_simple _) u.d u.marks k' e
  obtain ⟨σ,m⟩ := u.d
  obtain ⟨v,_,b,j,_,_,q,_⟩ :=
    (matching_active (u.g.lc_simple _) (u.g.lc_simple _) u.d u.marks u.k t (m (e z)) act).resolve_left u.bad
  exact ⟨_,b,j,q⟩

end LC.ZM

/-! ## ZMDegree -/
namespace LC.ZM
variable {V W : Type} {T : Graph W} {x y l m : W} {C : W → Col V}

structure Two (T : Graph W) (x l m : W) : Prop where
  ne : l ≠ m
  adj : ∀ i, T x i = true ↔ i = l ∨ i = m

def Full (T : Graph W) (x : W) := (∀ t, t ≠ x → T x t = true)

theorem Two.reverse (u : Two T x l m) : Two T x m l :=
  ⟨u.ne.symm,fun i => by rw [u.adj,or_comm]⟩

theorem Two.first (u : Two T x l m) : T x l = true := (u.adj _).mpr (.inl rfl)
theorem Two.last (u : Two T x l m) : T x m = true := u.reverse.first
theorem Two.off (u : Two T x l m) {i : W} (il : i ≠ l) (im : i ≠ m) : T x i = false := by
  exact Bool.not_eq_true _ |>.mp fun b => (u.adj _ |>.mp b).elim il im
theorem Two.left (u : Two T x l m) (g : Simple T) : l ≠ x := by
  intro e
  have t := u.first
  rw [e,g.diag] at t; contradiction
theorem Two.right (u : Two T x l m) (g : Simple T) : m ≠ x := u.reverse.left g

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G H K : Graph V} {R : V → Bool} {e : Frame R W} {i j : V}

omit [DecidableEq W] in
theorem Cross.bits (u : Cross K e x y i j) :
    row e K i x = true ∧ row e K i y = false := by
  exact ⟨by simpa [palette,col,u.ri,oneCol,row] using congrFun u.a i,
    by simpa [palette,col,u.ri,oneCol,u.ij,row] using congrFun u.b i⟩

omit [DecidableEq W] in
theorem Cross.stable (u : Cross K e x y i j) :
    wt (change (part e K) (row e K i) x) = wt (row e K i) := by
  have kp : wt (fun t => !R t) ≤ 5 := by rw [←card_free,←Fintype.card_congr e]; exact u.k
  obtain ⟨f,a⟩ := align_frame (u.g.lc_simple _) (u.g.lc_simple _) u.d u.marks kp e
  have r : wt (row e (lc K (e x)) i) = wt (row e (lc K (e y)) i) := by
    rw [a i u.ri]
    apply wt_eq (f.trans e.symm)
    intro t; simp [row]
  have q : change (part e K) (row e K i) y = row e K i := by
    funext z; simp [change,u.bits.2]
  rwa [row_eq u.g u.ri,row_eq u.g u.ri,q] at r

omit [DecidableEq W] in
theorem Cross.degree (u : Cross K e x y i j) :
    (∃ l m, Two (part e K) x l m) ∨ (Full (part e K) x ∧ Fintype.card W = 5) := by
  classical
  let T := part e K
  let S := Finset.univ.filter fun t => T x t = true
  have g : Simple T := u.g.part_simple _
  have xx : x ∉ S := by simp [S,g.diag]
  have b := Finset.card_le_univ (insert x S)
  rw [Finset.card_insert_of_not_mem xx] at b
  have k := u.k
  have sn : 0 < S.card := by
    by_contra h
    have f (i : W) : T x i = false := by
      by_contra bad
      have z : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using bad⟩
      exact h (Finset.card_pos.mpr ⟨i,z⟩)
    have p : pivotColors (palette e K) T x = palette e K := by
      funext i; simp [pivotColors,f]
    exact u.nz (by change delta _ (pivotColors _ T x) _ = _; rw [p,delta,sub_self])
  have ev : S.card % 2 = 0 := by
    let Z : Graph W := fun _ _ => false
    have s : changes T Z x = S.card := by simp [changes,Z,S]
    have p : change Z (row e K i) x = row e K i := by funext t; simp [change,Z]
    have t := pivot_parity (part e K) Z (row e K i) x
    rw [p,u.bits.1,if_pos (Eq.refl true),u.stable] at t
    rw [←s,←t]
    omega
  by_cases t : S.card = 2
  · obtain ⟨l,m,lm,q⟩ := Finset.card_eq_two.mp t
    exact .inl ⟨l,m,lm,fun i => by
      have e := Finset.ext_iff.mp q i
      simpa [S,T] using e⟩
  have z : Fintype.card W = 5 := by omega
  have r : insert x S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_not_mem xx]; omega
  refine .inr ⟨?_,z⟩
  intro i ne
  have q : i ∈ insert x S := r.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp ((Finset.mem_insert.mp q).resolve_left ne)).2

omit [DecidableEq V] [DecidableEq W] in
theorem Two.loss (f : Two T x l m) {c : Col V}
    (neg : delta C (pivotColors C T x) c < 0) : C l = c ∨ C m = c := by
  classical
  by_contra bad
  have e : freq C c ≤ freq (pivotColors C T x) c := by
    unfold freq
    apply Finset.sum_le_sum
    intro i _
    by_cases u : C i = c
    · have il : i ≠ l := fun h => bad (.inl (h ▸ u))
      have im : i ≠ m := fun h => bad (.inr (h ▸ u))
      simp [pivotColors,f.off il im,u]
    simp [u]
  unfold delta cnt at neg
  omega

omit [DecidableEq V] [DecidableEq W] in
theorem Two.loss_pair (f : Two T x l m) {c d : Col V} (ne : c ≠ d)
    (p : delta C (pivotColors C T x) c < 0)
    (q : delta C (pivotColors C T x) d < 0) :
    (C l = c ∧ C m = d) ∨ (C l = d ∧ C m = c) := by
  rcases f.loss p with a|a <;> rcases f.loss q with b|b
  · exact (ne (a.symm.trans b)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  exact (ne (a.symm.trans b)).elim

omit [DecidableEq W] in
theorem Cross.neighbors (u : Cross K e x y i j) (f : Two (part e K) x l m) :
    (palette e K l = oneCol i ∧ palette e K m = oneCol j) ∨
    (palette e K l = oneCol j ∧ palette e K m = oneCol i) ∨
    (palette e K l = nilC ∧ palette e K m = addC (oneCol i) (oneCol j)) ∨
    (palette e K l = addC (oneCol i) (oneCol j) ∧ palette e K m = nilC) := by
  obtain ⟨a,b,c⟩ := u.double.base
  rw [u.a] at a
  rw [u.b] at b
  rw [u.a,u.b] at c
  rcases u.double.unit_change u.k with ⟨p,_,_⟩|⟨p,_,_⟩
  · have e := f.loss_pair (alpha_diff u.ij) (by rw [a,p]; omega) (by rw [b,p]; omega)
    exact e.imp_right (fun h => .inl h)
  · have ne := Ne.symm ((zero_sum _ _).not.mpr (alpha_diff u.ij))
    exact .inr (.inr (f.loss_pair ne (by omega) (by rw [c,p]; omega)))

end LC.ZM

/-! ## ZMFull -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {T : Graph W} {x y l m w : W}

theorem more {α : Type} [Fintype α] (k : Fintype.card α = 5) (s : Finset α) (h : s.card < 5) :
    ∃ z, z ∉ s := by
  classical
  by_contra bad
  have eq : s = Finset.univ := by
    ext z
    have zz : z ∈ s := Classical.byContradiction (fun n => bad ⟨z,n⟩)
    simp [zz]
  rw [eq,Finset.card_univ,k] at h
  omega

theorem fill5 (k : Fintype.card W = 5) (xy : x ≠ y) (lx : l ≠ x) (ly : l ≠ y) :
    ∃ m w, Four x y l m ∧ Away x y l m w := by
  obtain ⟨m,u⟩ := more k {l,x,y} (by simp [xy,lx,ly])
  simp at u
  obtain ⟨w,v⟩ := more k {m,l,x,y} (by simp [u.1,u.2.1,u.2.2,xy,lx,ly])
  simp at v
  exact ⟨m,w,⟨xy,lx,ly,u.2.1,u.2.2,Ne.symm u.1⟩,v.2.2.1,v.2.2.2,v.2.1,v.1⟩

omit [DecidableEq W] [Fintype W] in
theorem Full.left (f : Full T x) (g : Simple T) {t : W} (tx : t ≠ x) :
    T t x = true := (g.symm _ _).trans (f t tx)

theorem full_mask (f : Full T x) (g : Simple T) (r : Four x y l m) (a : Away x y l m w)
    (k : Fintype.card W ≤ 5) (p : W → Bool) (u : wt (change T p x) = wt p)
    (px : p x = true) (py : p y = false) :
    (p l).toNat + (p m).toNat + (p w).toNat = 2 := by
  simp [wt,sum5 r a k,change,px,py,g.diag,f _ r.xy.symm,f _ r.lx,f _ r.mx,f _ a.1] at u
  have v (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have vl := v (p l)
  have vm := v (p m)
  have vw := v (p w)
  omega

set_option maxHeartbeats 1800000

theorem full_full (f : Full T x) (z : Full T y) (g : Simple T)
    (r : Four x y l m) (a : Away x y l m w)
    (k : Fintype.card W ≤ 5) (p : W → Bool)
    (px : p x = true) (py : p y = false)
    (pl : p l = false) (pm : p m = true) (pw : p w = true)
    (eq : signature (lc T x) (change T p x) = signature (lc T y) p) : False := by
  simp [signature,wt,change,sum5 r a k,lc,px,py,pl,pm,pw,
    g.diag,g.symm y x,g.symm l x,g.symm m x,g.symm l y,g.symm m y,g.symm m l,
    g.symm w x,g.symm w y,g.symm w l,g.symm w m,
    r.xy,r.lx,r.ly,r.mx,r.my,r.lm,a.1,a.2.1,a.2.2.1,a.2.2.2,
    r.xy.symm,r.lx.symm,r.ly.symm,r.mx.symm,r.my.symm,r.lm.symm,
    a.1.symm,a.2.1.symm,a.2.2.1.symm,a.2.2.2.symm,
    f _ r.xy.symm,f _ r.lx,f _ r.mx,f _ a.1,z _ r.ly,z _ r.my,z _ a.2.1] at eq
  have v (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have vl := v (T l m)
  have vm := v (T m w)
  have vw := v (T l w)
  omega

theorem full_two (f : Full T x) (z : Two T y x l) (g : Simple T)
    (r : Four x y l m) (a : Away x y l m w)
    (k : Fintype.card W ≤ 5) (p : W → Bool)
    (px : p x = true) (py : p y = false)
    (pl : p l = false) (pm : p m = true) (pw : p w = true)
    (eq : signature (lc T x) (change T p x) = signature (lc T y) p) : False := by
  simp [signature,wt,change,sum5 r a k,lc,px,py,pl,pm,pw,
    g.diag,g.symm y x,g.symm l x,g.symm m x,g.symm l y,g.symm m y,g.symm m l,
    g.symm w x,g.symm w y,g.symm w l,g.symm w m,
    r.xy,r.lx,r.ly,r.mx,r.my,r.lm,a.1,a.2.1,a.2.2.1,a.2.2.2,
    r.xy.symm,r.lx.symm,r.ly.symm,r.mx.symm,r.my.symm,r.lm.symm,
    a.1.symm,a.2.1.symm,a.2.2.1.symm,a.2.2.2.symm,
    f _ r.xy.symm,f _ r.lx,f _ r.mx,f _ a.1,z.last,z.off r.mx r.lm.symm,
    z.off a.1 a.2.2.1] at eq
  have v (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have vl := v (T l m)
  have vm := v (T m w)
  have vw := v (T l w)
  omega

end LC.ZM

/-! ## ZMTwo -/
namespace LC.ZM
variable {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable {K : Graph V} {R : V → Bool} {e : Frame R W} {x y l m : W} {i j : V}

omit [DecidableEq W] [Fintype V] [Fintype W] in
theorem unit_nonzero (i : V) : oneCol i ≠ nilC := by
  intro t; have u := congrFun t i; simp [oneCol,nilC] at u

omit [DecidableEq W] in
theorem Cross.edge_pair (u : Cross K e x y i j)
    (t : ∃ l m, Two (part e K) y l m) (a : part e K x y = true) :
    ∃ l, Two (part e K) y x l ∧ palette e K l = oneCol j := by
  obtain ⟨l,m,f⟩ := t
  have g := u.g.part_simple e
  have s : ∃ l, Two (part e K) y x l := by
    rcases (f.adj x).mp ((g.symm _ _).trans a) with rfl|rfl
    · exact ⟨_,f⟩
    exact ⟨_,f.reverse⟩
  obtain ⟨v,q⟩ := s
  refine ⟨v,q,?_⟩
  rcases u.flip.neighbors q with ⟨z,_⟩|⟨_,p⟩|⟨z,_⟩|⟨z,_⟩
  · exact (alpha_diff u.ij (u.a.symm.trans z)).elim
  · exact p
  · exact (unit_nonzero i (u.a.symm.trans z)).elim
  exact (moved (unit_nonzero j) (oneCol i) (z.symm.trans u.a)).elim

omit [DecidableEq W] in
theorem Cross.no_full (u : Cross K e x y i j) (f : Full (part e K) x)
    (k : Fintype.card W = 5) : False := by
  classical
  let T := part e K
  let p := row e K i
  have g : Simple T := u.g.part_simple e
  have val (l : W) (pl : p l = false) {m w : W}
      (r : Four x y l m) (a : Away x y l m w) : p m = true ∧ p w = true := by
    have v := full_mask f g r a u.k p u.stable u.bits.1 u.bits.2
    rw [pl,Bool.toNat_false] at v
    have le1 (q : Bool) : q.toNat ≤ 1 := by cases q <;> simp
    have ml := le1 (p m)
    have wl := le1 (p w)
    have pm : (p m).toNat = 1 := by omega
    have pw : (p w).toNat = 1 := by omega
    exact ⟨by simpa using pm,by simpa using pw⟩
  rcases u.flip.degree with t|⟨s,_⟩
  · obtain ⟨l,v,b⟩ := u.edge_pair t (f _ u.xy.symm)
    have lx := v.ne.symm
    have ly := v.right g
    have pl : p l = false := by
      simpa [p,palette,col,row,u.ri,oneCol,u.ij] using congrFun b i
    obtain ⟨m,w,r,a⟩ := fill5 k u.xy lx ly
    obtain ⟨pm,pw⟩ := val l pl r a
    exact full_two f v g r a u.k p u.bits.1 u.bits.2 pl pm pw u.signature_i
  have ex : ∃ l, l ≠ x ∧ l ≠ y ∧ p l = false := by
    obtain ⟨l,hl⟩ := more k {x,y} (by simp [u.xy])
    simp at hl
    obtain ⟨m,w,r,a⟩ := fill5 k u.xy hl.1 hl.2
    have v := full_mask f g r a u.k p u.stable u.bits.1 u.bits.2
    by_cases pl : p l = false
    · exact ⟨l,hl.1,hl.2,pl⟩
    by_cases pm : p m = false
    · exact ⟨m,r.mx,r.my,pm⟩
    have tl : p l = true := by simpa using pl
    have tm : p m = true := by simpa using pm
    simp [tl,tm] at v
    exact ⟨w,a.1,a.2.1,v⟩
  obtain ⟨l,lx,ly,pl⟩ := ex
  obtain ⟨m,w,r,a⟩ := fill5 k u.xy lx ly
  obtain ⟨pm,pw⟩ := val l pl r a
  exact full_full f s g r a u.k p u.bits.1 u.bits.2 pl pm pw u.signature_i

omit [DecidableEq W] in
theorem Cross.two (u : Cross K e x y i j) : ∃ l m, Two (part e K) x l m := by
  rcases u.degree with t|⟨a,k⟩
  · exact t
  exact (u.no_full a k).elim

end LC.ZM

/-! ## ZMLoss -/
namespace LC.ZM
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {C D : W → Col V} {T : Graph W} {x y l m : W} {a b c : Col V}
variable {K : Graph V} {R : V → Bool} {e : Frame R W} {i j : V}

omit [DecidableEq W] [DecidableEq V] in
theorem loss_set {s : Finset W} (gone : ∀ t ∈ s, T x t = true ∧ C t = c)
    (none : ∀ t, T x t = true → addC (C x) (C t) ≠ c) :
    delta C (pivotColors C T x) c ≤ -(s.card : ℤ) := by
  classical
  have p (t : W) : (if pivotColors C T x t = c then 1 else 0) +
      (if t ∈ s then 1 else 0) ≤ if C t = c then 1 else 0 := by
    by_cases u : t ∈ s
    · obtain ⟨q,z⟩ := gone t u
      have nz := none t q
      have t' : pivotColors C T x t ≠ c := by simpa only [pivotColors,q,if_true] using nz
      simp [t',u,z]
    cases v : T x t
    · simp [pivotColors,v,u]
    simp [pivotColors,v,u,none t v]
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)
  rw [Finset.sum_add_distrib] at q
  have t : (∑ i, if i ∈ s then 1 else 0) = s.card := by
    rw [← Finset.sum_filter]
    simp
  rw [t] at q
  change freq (pivotColors C T x) c + s.card ≤ freq C c at q
  unfold delta cnt
  omega

omit [DecidableEq W] [DecidableEq V] in
theorem Double.bound (d : Double C D a b) (k : Fintype.card W ≤ 5) (c : Col V) :
    -1 ≤ delta C D c := by
  obtain ⟨t,u,v⟩ := d.base
  have e := (d.unit_change k).imp (fun p => p.1) (fun p => p.1)
  by_cases z : c = nilC
  · rw [z]; omega
  by_cases q : c = a
  · rw [q]; omega
  by_cases w : c = b
  · rw [w]; omega
  by_cases x : c = addC a b
  · rw [x]; omega
  rw [d.outside k (show Outside a b c from ⟨z,q,w,x⟩)]
  omega

set_option maxHeartbeats 900000 in
theorem Cross.limit_act (u : Cross K e x y i j) {z : W}
    (act : delta (pivotColors (palette e K) (part e K) x)
      (pivotColors (pivotColors (palette e K) (part e K) x) (lc (part e K) x) z) nilC ≠ 0) :
    (∃ s, pivotColors (palette e K) (part e K) x z = oneCol s) ∧
    ∀ c, -1 ≤ delta (pivotColors (palette e K) (part e K) x)
      (pivotColors (pivotColors (palette e K) (part e K) x) (lc (part e K) x) z) c := by
  have a : part e (lc K (e x)) = lc (part e K) x := part_eq _ _ _
  rw [←palette_pivot u.g,←a] at act ⊢
  obtain ⟨_,d,w⟩ := u.active_double act
  exact ⟨w,d.bound u.k⟩

omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem no_unit_sum (ij : i ≠ j) (a : V) : addC (oneCol i) (oneCol j) ≠ oneCol a := by
  intro z
  have p := congrFun z i
  have q := congrFun z j
  simp [addC,oneCol,ij,Ne.symm ij] at p q
  exact ij (p.trans q.symm)

theorem Cross.nonadj (u : Cross K e x y i j) : part e K x y = false := by
  by_contra b
  let T := part e K
  let C := palette e K
  let A := lc T x
  let D := pivotColors C T x
  have g : Simple T := u.g.part_simple _
  have xy : T x y = true := by simpa [T] using b
  obtain ⟨l,p,cl⟩ := u.flip.edge_pair u.two ((g.symm y x).trans xy)
  obtain ⟨m,q,cm⟩ := u.edge_pair u.flip.two xy
  have lm : l ≠ m := by
    intro e
    exact alpha_diff u.ij (cl.symm.trans ((congrArg _ e).trans cm))
  have yl : T y l = false := q.off (p.right g) lm
  have xm : T x m = false := p.off (q.right g) lm.symm
  have vx : D x = oneCol i := by simp [D,C,pivotColors,T,(u.g.part_simple e).diag,u.a]
  have vy : D y = addC (oneCol i) (oneCol j) := by
    simp only [D,pivotColors,xy,if_true,C,u.a,u.b]
  have vl : D l = nilC := by
    have el : T x l = true := p.last
    simp only [D,pivotColors,el,if_true,C,u.a,cl,dup]
  have vm : D m = oneCol j := by
    simp only [D,pivotColors,xm,Bool.false_eq_true,if_false,C,cm]
  have al : A y l = true := by
    have el : T x l = true := p.last
    simp [A,lc,yl,p.ne,xy,el]
  have none (v : W) (h : A y v = true) : addC (D y) (D v) ≠ nilC := by
    rw [vy,ne_eq,zero_sum]
    by_cases tx : T x v = true
    · rcases (p.adj v).mp tx with e|e
      · subst v; have t := (g.lc_simple x).diag y; rw [show A y y = false from t] at h; contradiction
      rw [e,vl]; exact (zero_sum _ _).not.mpr (alpha_diff u.ij)
    have ty : T y v = true := by simpa [A,lc,tx,T] using h
    rcases (q.adj v).mp ty with e|e
    · rw [e,vx]; exact no_unit_sum u.ij _
    rw [e,vm]; exact no_unit_sum u.ij _
  have t := loss_set (s := {l}) (T := A) (C := D) (x := y) (c := nilC)
    (by simpa using And.intro al vl) none
  rw [Finset.card_singleton] at t
  have nz : delta D (pivotColors D A y) nilC ≠ 0 := by omega
  obtain ⟨⟨s,bad⟩,_⟩ := u.limit_act nz
  exact no_unit_sum u.ij s (vy.symm.trans bad)

end LC.ZM

/-! ## ZMTwins -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {T : Graph W} {x y l m : W}

theorem twin_card (k : Fintype.card W ≤ 5) (s : Four x y l m) (g : Simple T)
    (sx : T x l = T x m) (sy : T y l = T y m) (p : W → Bool) (d : p l ≠ p m)
    (b : signature T p = signature (fun i j => T (Equiv.swap l m i) (Equiv.swap l m j)) p) :
    ∀ i j, T i j = T (Equiv.swap l m i) (Equiv.swap l m j) := by
  let q := Equiv.swap l m
  have eq (i : W) (il : i ≠ l) (im : i ≠ m) : T i l = T i m := by
    by_contra bad
    have ix : i ≠ x := fun u => bad (u.symm ▸ sx)
    have iy : i ≠ y := fun u => bad (u.symm ▸ sy)
    have unique (j : W) (jl : j ≠ l) (jm : j ≠ m) (t : T j l ≠ T j m) : j = i :=
      no_six k x y l m s.xy s.lx.symm s.mx.symm s.ly.symm s.my.symm s.lm ix iy il im
        (fun u => t (u.symm ▸ sx)) (fun u => t (u.symm ▸ sy)) jl jm
    have at_l (j : W) : T j l ≠ T (q j) (q l) ↔ j = i := by
      by_cases v : j = l
      · simp [v,q,g.diag,Ne.symm il]
      by_cases u : j = m
      · simp [u,q,g.symm l m,Ne.symm im]
      rw [show q j = j from Equiv.swap_apply_of_ne_of_ne v u,show q l = m from Equiv.swap_apply_left _ _]
      exact ⟨unique j v u,fun h => h.symm ▸ bad⟩
    have at_m (j : W) : T j m ≠ T (q j) (q m) ↔ j = i := by
      by_cases v : j = l
      · simp [v,q,g.symm m l,Ne.symm il]
      by_cases u : j = m
      · simp [u,q,g.diag,Ne.symm im]
      rw [show q j = j from Equiv.swap_apply_of_ne_of_ne v u,show q m = l from Equiv.swap_apply_right _ _]
      exact ⟨fun u' => unique j v u u'.symm,fun h => h.symm ▸ Ne.symm bad⟩
    apply no_path _ _ _ b s.lm il im d
    intro a c
    change T a c ≠ T (q a) (q c) ↔ _
    by_cases ca : c = l
    · rw [ca,at_l]; simp [PathDelta,Ne.symm il]
    by_cases cb : c = m
    · rw [cb,at_m]; simp [PathDelta,Ne.symm im]
    by_cases al : a = l
    · rw [al,g.symm l c,g.symm (q l) (q c),at_l]; simp [PathDelta,Ne.symm il]
    by_cases am : a = m
    · rw [am,g.symm m c,g.symm (q m) (q c),at_m]; simp [PathDelta,Ne.symm im]
    simp [q,Equiv.swap_apply_of_ne_of_ne al am,Equiv.swap_apply_of_ne_of_ne ca cb,
      PathDelta,al,am,ca,cb]
  intro a c
  by_cases ca : c = l
  · by_cases al : a = l
    · simp [ca,al,g.diag]
    by_cases am : a = m
    · simp [ca,am,g.symm l m]
    simpa [ca,Equiv.swap_apply_of_ne_of_ne al am] using eq a al am
  by_cases cb : c = m
  · by_cases al : a = l
    · simp [cb,al,g.symm l m]
    by_cases am : a = m
    · simp [cb,am,g.diag]
    simpa [cb,Equiv.swap_apply_of_ne_of_ne al am] using (eq a al am).symm
  rw [Equiv.swap_apply_of_ne_of_ne ca cb]
  by_cases al : a = l
  · rw [al,Equiv.swap_apply_left,g.symm l c,g.symm m c,eq c ca cb]
  by_cases am : a = m
  · rw [am,Equiv.swap_apply_right,g.symm l c,g.symm m c,eq c ca cb]
  rw [Equiv.swap_apply_of_ne_of_ne al am]

variable [Fintype V] [DecidableEq V] {K : Graph V} {R : V → Bool} {e : Frame R W} {i j : V}

omit [DecidableEq W] in
theorem Cross.pair_sum (u : Cross K e x y i j) (a : Two (part e K) x l m) :
    addC (palette e K x) (palette e K l) = addC (palette e K y) (palette e K m) := by
  rcases u.neighbors a with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩ <;>
    simp only [u.a,u.b,b,c,zz,cancel,cancel',dup]
  exact comm _ _

theorem Cross.no_twins (u : Cross K e x y i j)
    (a : Two (part e K) x l m) (b : Two (part e K) y l m) : False := by
  let T := part e K
  let C := palette e K
  have g : Simple T := u.g.part_simple e
  have q : T x = T y := by funext j; exact Bool.eq_iff_iff.mpr ((a.adj _).trans (b.adj _).symm)
  let r := Equiv.swap l m
  have c (v : W) : pivotColors C T x v = pivotColors C T y (r v) := by
    by_cases z : v = l
    · rw [z,show r l = m from Equiv.swap_apply_left _ _,pivotColors,pivotColors]
      rw [show T x l = true from a.first,show T y m = true from b.last,if_pos rfl,if_pos rfl]
      exact u.pair_sum a
    by_cases z' : v = m
    · rw [z',show r m = l from Equiv.swap_apply_right _ _,pivotColors,pivotColors]
      rw [show T x m = true from a.last,show T y l = true from b.first,if_pos rfl,if_pos rfl]
      exact u.pair_sum a.reverse
    rw [show r v = v from Equiv.swap_apply_of_ne_of_ne z z']
    simp [C,T,pivotColors,a.off z z',b.off z z']
  have aa : Agree e (r.trans e) (lc K (e x)) (lc K (e y)) := by
    apply align_cols
    intro t
    rw [palette_pivot u.g,palette_pivot u.g]
    exact c t
  have sep : palette e (lc K (e x)) l ≠ palette e (lc K (e x)) m := by
    rw [palette_pivot u.g]
    intro bad
    have v := c l
    have rm : r l = m := Equiv.swap_apply_left _ _
    rw [rm] at v
    have z : pivotColors C T x m = pivotColors C T y m := bad.symm.trans v
    simp only [C,T,pivotColors,a.last,b.last,if_true] at z
    exact u.double.diff (by rw [comm (palette e K x),comm (palette e K y)] at z; exact inj _ z)
  obtain ⟨v,vv⟩ := Function.ne_iff.mp sep
  have rv : R v = true := by
    by_contra bad
    have q := (Bool.not_eq_true _).mp bad
    simp [palette,col,q] at vv
  have neq : row e (lc K (e x)) v l ≠ row e (lc K (e x)) v m := by
    simpa [palette,col,row,rv] using vv
  have px : part e (lc K (e x)) = lc T x := part_eq _ _ _
  have py : part (r.trans e) (lc K (e y)) = fun i j => lc T x (r i) (r j) := by
    funext i j
    change part e (lc K (e y)) (r i) (r j) = _
    rw [part_eq]
    change lc T y (r i) (r j) = _
    simp only [lc,q]
  have s := signature_eq (u.g.lc_simple _) (u.g.lc_simple _) u.d aa v rv
  rw [px,py] at s
  have s₄ : Four x y l m := ⟨u.xy,a.left g,b.left g,a.right g,b.right g,a.ne⟩
  have tx : lc T x x l = lc T x x m := by rw [keep g,keep g]; exact a.first.trans a.last.symm
  have ty : lc T x y l = lc T x y m := by
    simp [lc,T,b.first,b.last,a.first,a.last,s₄.ly.symm,s₄.my.symm]
  apply u.bad
  apply glue (u.g.lc_simple _) (u.g.lc_simple _)
    (fun _ _ a b => fixed_graph (u.g.lc_simple _) (u.g.lc_simple _) u.d a b)
    e (r.trans e) (Equiv.refl _) (fun i z j => congrFun (aa i z) j)
  rw [px,py]
  exact twin_card u.k s₄ (g.lc_simple _) tx ty _ neq s

end LC.ZM

/-! ## ZMCollision -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W]
variable {T : Graph W} {x y l m w : W}

set_option maxHeartbeats 1800000

theorem at_collision (g : Simple T)
    (r : Four x y l m) (a : Away x y l m w)
    (k : Fintype.card W ≤ 5) (f : Two T x l m) (z : Two T y w m)
    (p : W → Bool)
    (px : p x = true) (py : p y = false)
    (pl : p l = !p m) (pw : p w = !p m)
    (eq : signature (lc T x) (change T p x) = signature (lc T y) p) :
    T l m = false ∧ (T w m = false → p m = true) := by
  have v (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have vl := v (T l m)
  have vm := v (T m w)
  have vw := v (T l w)
  have le (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp
  have lm := le (T l m)
  have mw := le (T m w)
  have lw := le (T l w)
  have z0 (b : Bool) : b = false ↔ b.toNat = 0 := by simp
  rw [g.symm w m,z0 (T l m),z0 (T m w)]
  cases pm : p m <;>
    simp [signature,wt,change,sum5 r a k,lc,px,py,pl,pw,pm,
      g.diag,g.symm y x,g.symm l x,g.symm m x,g.symm l y,g.symm m y,g.symm m l,
      g.symm w x,g.symm w y,g.symm w l,g.symm w m,
      r.xy,r.lx,r.ly,r.mx,r.my,r.lm,a.1,a.2.1,a.2.2.1,a.2.2.2,
      r.xy.symm,r.lx.symm,r.ly.symm,r.mx.symm,r.my.symm,r.lm.symm,
      a.1.symm,a.2.1.symm,a.2.2.1.symm,a.2.2.2.symm,
      f.first,f.last,z.first,z.last,f.off r.ly.symm r.my.symm,
      f.off a.2.2.1 a.2.2.2,z.off a.2.2.1.symm r.lm] at eq <;>
    simp only [Bool.false_eq_true,eq_self_iff_true,implies_true,and_true] <;> omega

variable [Fintype V] [DecidableEq V] {K : Graph V} {R : V → Bool} {e : Frame R W} {i j : V}

theorem Cross.collision (u : Cross K e x y i j) (f : Two (part e K) x l m) (z : Two (part e K) y w m)
    (lw : l ≠ w) : part e K l m = false ∧ (part e K w m = false → row e K i m = true) := by
  have g := u.g.part_simple e
  have off : part e K y x = false := by rw [g.symm,u.nonadj]
  have ly : l ≠ y := by intro v; have q := f.first; rw [v,u.nonadj] at q; contradiction
  have my : m ≠ y := by intro v; have q := f.last; rw [v,u.nonadj] at q; contradiction
  have wx : w ≠ x := by intro v; have q := z.first; rw [v,off] at q; contradiction
  have r : Four x y l m := ⟨u.xy,f.left g,ly,f.right g,my,f.ne⟩
  have h : Away x y l m w := ⟨wx,z.left g,lw.symm,z.ne⟩
  have pl := congrFun (u.pair_sum f) i
  have pw := congrFun (u.flip.pair_sum z) i
  have i1 : K i (e x) = true := u.bits.1
  have i2 : K i (e y) = false := u.bits.2
  simp [addC,palette,col,u.ri,i1,i2] at pl pw
  exact at_collision g r h u.k f z (row e K i)
    u.bits.1 u.bits.2 (by simpa using congrArg Bool.not pl) pw u.signature_i

theorem Cross.overlap (u : Cross K e x y i j) :
    ∃ l m w, Two (part e K) x l m ∧ Two (part e K) y w m ∧ l ≠ w := by
  obtain ⟨l,m,f⟩ := u.two
  obtain ⟨w,v,z⟩ := u.flip.two
  have g := u.g.part_simple e
  have off : part e K y x = false := by rw [g.symm,u.nonadj]
  have ly : l ≠ y := by intro t; have q := f.first; rw [t,u.nonadj] at q; contradiction
  have my : m ≠ y := by intro t; have q := f.last; rw [t,u.nonadj] at q; contradiction
  have wx : w ≠ x := by intro t; have q := z.first; rw [t,off] at q; contradiction
  have vx : v ≠ x := by intro t; have q := z.last; rw [t,off] at q; contradiction
  have pick : ∃ l m w, Two (part e K) x l m ∧ Two (part e K) y w m := by
    by_cases wl : w = l
    · subst w; exact ⟨_,_,_,f.reverse,z.reverse⟩
    by_cases wm : w = m
    · subst w; exact ⟨_,_,_,f,z.reverse⟩
    by_cases vl : v = l
    · subst v; exact ⟨_,_,_,f.reverse,z⟩
    by_cases vm : v = m
    · subst v; exact ⟨_,_,_,f,z⟩
    exact (z.ne.symm (no_six u.k x y l m u.xy (f.left g).symm (f.right g).symm
      ly.symm my.symm f.ne wx (z.left g) wl wm vx (z.right g) vl vm)).elim
  obtain ⟨a,b,c,p,q⟩ := pick
  exact ⟨a,b,c,p,q,fun t => u.no_twins p (by rwa [t])⟩

end LC.ZM

/-! ## ZMActive -/
namespace LC.ZM
variable {V W : Type} [DecidableEq W] [Fintype W] [Fintype V] [DecidableEq V]
variable {K : Graph V} {R : V → Bool} {e f : Frame R W} {x y l m w : W} {i j : V}

omit [DecidableEq W] [DecidableEq V] in
theorem gain {C : W → Col V} {T : Graph W}
    (edge : T x y = true) (move : addC (C x) (C y) = nilC)
    (none : ∀ t, T x t = true → C t ≠ nilC) :
    delta C (pivotColors C T x) nilC ≠ 0 := by
  classical
  have e : freq C nilC < freq (pivotColors C T x) nilC := by
    unfold freq
    apply Finset.sum_lt_sum
    · intro t _
      cases q : T x t
      · simp [pivotColors,q]
      simp [none t q]
    exact ⟨y,Finset.mem_univ _,by simp [pivotColors,edge,move,none y edge]⟩
  unfold delta cnt
  omega

omit [DecidableEq W] in
theorem Cross.shared_color (u : Cross K e x y i j) (f : Two (part e K) x l m)
    (p : row e K i m = true) (q : row e K j m = true) :
    palette e K l = nilC ∧ palette e K m = addC (oneCol i) (oneCol j) := by
  have t : palette e K m i = true := by simp [palette,col,u.ri,show K i (e m) = true from p]
  have s : palette e K m j = true := by simp [palette,col,u.flip.ri,show K j (e m) = true from q]
  rcases u.neighbors f with ⟨_,z⟩|⟨_,z⟩|v|⟨_,z⟩
  · simp [z,oneCol,u.ij] at t
  · simp [z,oneCol,u.ij.symm] at s
  · exact v
  simp [z,nilC] at t

theorem impossible_cross (u : Cross K e x y i j) : False := by
  obtain ⟨l,m,w,f,z,lw⟩ := u.overlap
  obtain ⟨lm,v⟩ := u.collision f z lw
  obtain ⟨wm,v'⟩ := u.flip.collision z f lw.symm
  obtain ⟨ll,mm⟩ := u.shared_color f (v wm) (v' lm)
  let T := part e K
  let C := palette e K
  let A := lc T x
  let D := pivotColors C T x
  have g : Simple T := u.g.part_simple _
  have ly : l ≠ y := by intro t; have h := f.first; rw [t,u.nonadj] at h; contradiction
  have my : m ≠ y := by intro t; have h := f.last; rw [t,u.nonadj] at h; contradiction
  have wx : w ≠ x := by intro t; have h := z.first; rw [t,(u.g.part_simple e).symm,u.nonadj] at h; contradiction
  have ax : A m x = true := by
    rw [show A m x = A x m from (g.lc_simple x).symm m x]; unfold A; rw [keep g]; exact f.last
  have al : A m l = true := by
    simp [A,lc,T,(u.g.part_simple e).symm m l,f.last,f.first,f.ne.symm,lm]
  have ay : A m y = true := by
    simp [A,lc,T,(u.g.part_simple e).symm m y,u.nonadj,z.last]
  have aw : A m w = false := by
    simp [A,lc,T,(u.g.part_simple e).symm m w,f.off lw.symm z.ne,wm]
  have cx : D x = oneCol i := by
    simp [D,C,T,pivotColors,(u.g.part_simple e).diag,u.a]
  have cy : D y = oneCol j := by simp [D,C,T,pivotColors,u.nonadj,u.b]
  have cl : D l = oneCol i := by simp [D,C,T,pivotColors,f.first,u.a,ll]
  have cm : D m = oneCol j := by simp [D,C,T,pivotColors,f.last,u.a,mm]
  have cs (s : W) (t : A m s = true) : D s = oneCol i ∨ D s = oneCol j := by
    by_cases sx : s = x
    · exact .inl (sx.symm ▸ cx)
    by_cases sy : s = y
    · exact .inr (sy.symm ▸ cy)
    by_cases sl : s = l
    · exact .inl (sl.symm ▸ cl)
    have sm : s ≠ m := by intro h; rw [h,show A m m = false from (g.lc_simple _).diag _] at t; contradiction
    have sw := no_six u.k x y l m u.xy (f.left g).symm (f.right g).symm ly.symm my.symm f.ne
      wx (z.left g) lw.symm z.ne sx sy sl sm
    rw [sw,aw] at t; contradiction
  have nz : delta D (pivotColors D A m) nilC ≠ 0 := by
    apply gain (y := y) ay (by rw [cy,cm,dup])
    intro s t
    rcases cs _ t with r|r <;> rw [r] <;> exact unit_nonzero _
  have drop : delta D (pivotColors D A m) (oneCol i) ≤ -2 := by
    have v : ∀ s ∈ ({x,l} : Finset W), A m s = true ∧ D s = oneCol i := by
      intro s t
      simp at t
      rcases t with rfl|rfl
      · exact ⟨ax,cx⟩
      exact ⟨al,cl⟩
    have r (s : W) (t : A m s = true) : addC (D m) (D s) ≠ oneCol i := by
      rcases cs _ t with q|q
      · rw [cm,q]; exact no_unit_sum u.ij.symm _
      rw [cm,q,dup]; exact (unit_nonzero _).symm
    simpa [(f.left g).symm] using loss_set v r
  have t := (u.limit_act nz).2 (oneCol i)
  change -1 ≤ delta D (pivotColors D A m) (oneCol i) at t
  omega

theorem active_iso {G H : Graph V} (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H)
    (act : delta (palette e G) (pivotColors (palette e G) (part e G) x) nilC ≠ 0) :
    Iso R G H := by
  by_contra bad
  obtain ⟨_,_,_,u⟩ := to_cross g h d r k a act bad
  exact impossible_cross u

end LC.ZM

/-! ## ZMMain -/
namespace LC.Split
open ZM

def StableStep : Prop :=
  ∀ {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    {A B : Graph W} {C : W → Col V} {R : V → Bool} {z : V → Col V},
    Simple A → Simple B → Fintype.card W ≤ 5 →
    (∀ i : Named R, z i i = false) → (∀ x i, C x i = true → R i = true) →
    2 ≤ Fintype.card (Named R) → Equal R C z A B → Stable C A → Stable C B → Ciso C C A B

theorem stable_of_counterexample {W V : Type} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] {R : V → Bool} {G H : Graph V}
    {e f : Frame R W} (g : Simple G) (h : Simple H) (d : Deck R G H)
    (r : 2 ≤ wt R) (k : Fintype.card W ≤ 5) (a : Agree e f G H)
    (bad : ¬Iso R G H) : Stable (palette e G) (part e G) := by
  intro x
  by_contra t
  apply bad
  apply active_iso (x := x) g h d r k a
  unfold delta cnt
  omega

theorem main_of_stable (step : StableStep) : Bound 5 := by
  intro V _ _ R G H r k g h d
  let e : Frame R (Free R) := Equiv.refl _
  obtain ⟨f,a⟩ := align_frame g h d r k e
  have eq := agree_cols a
  have c : Fintype.card (Free R) ≤ 5 := by rwa [card_free]
  have m : 2 ≤ Fintype.card (Named R) := by
    have dd (x : V) : (R x).toNat = if R x then 1 else 0 := by cases R x <;> rfl
    simpa only [Named,Fintype.card_subtype,wt,dd,←Finset.sum_filter,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.mul_one] using r
  by_contra bad
  have first := stable_of_counterexample g h d r c a bad
  have back : Agree f e H G := fun i ri => (a i ri).symm
  have second := stable_of_counterexample h g d.symm r c back (fun v => bad v.symm)
  rw [←eq] at second
  have hh : Equal R (palette e G) (col R G) (part e G) (part f H) := score_agree g h d a
  have z (i : Named R) : col R G i i = false := by simp [col,g.diag]
  have support (x : Free R) (i : V) : palette e G x i = true → R i = true :=
    fun u => (Bool.and_eq_true _ _ |>.mp u).1
  obtain ⟨p,t,q⟩ := step (g.part_simple e) (h.part_simple f) c z support m hh first second
  apply bad
  apply glue g h (fun _ _ i j => fixed_graph g h d i j) e f p _ q
  intro i ri x
  have f := t x
  conv_rhs at f => rw [eq]
  simpa [row,palette,col,ri] using congrFun f i

end LC.Split

/-! ## PMTwo -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype V] [Fintype W] {A B : Graph W}
  {C : W → Col V} {R : V → Bool} {z : V → Col V}

structure PairCross (C : W → Col V) (A : Graph W) : Prop where
  graph : Simple A
  stable : Stable C A
  two : Fintype.card (Subtype (N C)) = 2
  mixed : ¬ Apart C A

def Leaves (C : W → Col V) (T : Graph W) :=
  (∀ x y, N C x → N C y → T x y = false) ∧
  (∀ x y u, N C x → T x y = true → T x u = true → y = u)

omit [Fintype V] [Fintype W] in
theorem leaves_move {D : W → Col V} (a : Leaves C A)
    (p : Equiv.Perm W) (c : ∀ x, N C x ↔ N D (p x))
    (e : ∀ x y, A x y = B (p x) (p y)) : Leaves D B := by
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := p.surjective x
    obtain ⟨v,rfl⟩ := p.surjective y
    rw [←c,←c,←e]; exact a.1 u v
  intro x y u
  obtain ⟨l,rfl⟩ := p.surjective x
  obtain ⟨m,rfl⟩ := p.surjective y
  obtain ⟨n,rfl⟩ := p.surjective u
  rw [←c,←e,←e]
  exact fun r s t => congrArg p (a.2 l m n r s t)

namespace PairCross
variable (d : PairCross C A)
include d
theorem pair (x : W) (hx : N C x) :
    ∃ y, N C y ∧ x ≠ y ∧ C x = C y ∧ A x y = true := by
  obtain ⟨u,v,w,hu,c,_,h,_⟩ := cross_pair d.graph d.stable d.mixed
  have hv : N C v := fun t => hu (c.trans t)
  have ne : u ≠ v := by intro e; rw [e,d.graph.diag] at h; contradiction
  rcases two_exhaust d.two hu hv ne _ hx with rfl|rfl
  · exact ⟨_,hv,ne,c,h⟩
  exact ⟨_,hu,ne.symm,c.symm,(d.graph.symm _ _).trans h⟩

theorem full (x y : W) (hx : N C x) (hy : N C y) (e : x ≠ y) :
    C x = C y ∧ A x y = true := by
  obtain ⟨u,hu,n,c,t⟩ := d.pair x hx
  rcases two_exhaust d.two hx hy e _ hu with f|f
  · exact (n f.symm).elim
  rw [←f]; exact ⟨c,t⟩

theorem mono (x y : W) (hx : N C x) (hy : N C y) : C x = C y := by
  by_cases e : x = y
  · rw [e]
  exact (d.full _ _ hx hy e).1

theorem one (x : W) (hx : N C x) : neigh C A x nilC = 1 := by
  classical
  rw [local_balance d.stable]
  obtain ⟨y,hy,e,c,t⟩ := d.pair x hx
  have q (v : W) : (A x v = true ∧ C v = C x) ↔ v = y := by
    constructor
    · rintro ⟨h,h'⟩
      have n : N C v := fun l => hx (h'.symm.trans l)
      rcases two_exhaust d.two hx hy e v n with rfl|f
      · rw [d.graph.diag] at h; contradiction
      exact f
    rintro rfl
    exact ⟨t,c.symm⟩
  simp [neigh,q]

theorem unique (x y u : W) (hx : N C x) (hy : Z C y) (hu : Z C u)
    (a : A x y = true) (b : A x u = true) : y = u := by
  classical
  by_contra e
  let f := fun v => if A x v = true ∧ C v = nilC then 1 else (0 : ℕ)
  have t := Finset.sum_le_sum_of_subset (f:=f) (Finset.subset_univ ({y,u} : Finset W))
  change _ ≤ neigh C A x nilC at t
  rw [d.one x hx] at t
  rw [Finset.sum_pair e] at t
  simp [f,a,b,show C y = nilC from hy,show C u = nilC from hu] at t

variable [DecidableEq W]
noncomputable def mark (C : W → Col V) (x : W) : Bool := decide (N C x)

theorem leaves : Leaves C (flip A (mark C)) := by
  have zero (x y) (hx : N C x) (hy : N C y) : flip A (mark C) x y = false := by
    by_cases e : x = y
    · subst y; simp [flip,d.graph.diag]
    simp [flip,mark,hx,hy,e,(d.full _ _ hx hy e).2]
  refine ⟨zero,?_⟩
  intro x y u hx t v
  have q (i) (l : flip A (mark C) x i = true) : Z C i ∧ A x i = true := by
    by_cases r : Z C i
    · exact ⟨r,by simpa [flip,mark,show ¬N C i from fun b => b r] using l⟩
    rw [zero _ _ hx r] at l; contradiction
  exact d.unique _ _ _ hx (q _ t).1 (q _ v).1 (q _ t).2 (q _ v).2

theorem read (m : ∀ i : Named R, z i i = false) (w : Center R W)
    (l : Leaves (paint C z A w) (card C A w)) :
    (∀ x, N (paint C z A w) x ↔ N C x) ∧ card C A w = flip A (mark C) := by
  rcases w with i|u
  · have eq (x) : N (actColor C (z i) i) x ↔ N C x := not_congr (marked_zero C _ _ (m i) _)
    refine ⟨eq,?_⟩
    obtain ⟨x,y,_,hx,c,_,t,_⟩ := cross_pair d.graph d.stable d.mixed
    have hy : N C y := fun a => hx (c.trans a)
    have q := l.1 _ _ ((eq x).mpr hx) ((eq y).mpr hy)
    have s : C x i = true := by
      by_contra bad
      simp [card,flip,bad,t] at q
    have f : (fun x => C x i) = mark C := by
      funext j
      by_cases r : N C j
      · simp [mark,r,hx,d.mono j x r hx,s]
      have a : C j = nilC := Classical.byContradiction r
      simp [mark,r,a,nilC]
    exact congrArg (flip A) f
  by_cases hu : N C u
  · have b := d.one u hu
    obtain ⟨j,t,hj⟩ := (neighbor_iff (C:=C) (A:=A) nilC u).mp (by omega)
    have a1 : N (pivotColors C A u) u := by simpa [N,pivotColors,d.graph.diag] using hu
    have a2 : N (pivotColors C A u) j := by simpa [N,pivotColors,t,hj] using hu
    have no := l.1 _ _ a1 a2
    simp [card,keep d.graph,t] at no
  have cu : C u = nilC := Classical.byContradiction hu
  have p : paint C z A (.inr u : Center R W) = C := by
    funext y; simp [paint,pivotColors,cu]
  rw [p] at l ⊢
  have all (x) (hx : N C x) : A u x = true := by
    obtain ⟨y,hy,_,_,t⟩ := d.pair x hx
    have o := l.1 _ _ hx hy
    simp [card,lc,t] at o
    exact o.1.2
  have off (y) (hy : Z C y) : A u y = false := by
    obtain ⟨x,_,_,hx,_⟩ := cross_pair d.graph d.stable d.mixed
    have ax := all x hx
    have xu := (d.graph.symm x u).trans ax
    by_cases e : u = y
    · subst y; exact d.graph.diag _
    have n : x ≠ y := fun eq => hx (eq.symm ▸ hy)
    have xoff : A x y = false := by
      apply Classical.byContradiction; intro q
      exact e (d.unique x u y hx cu hy xu (by simpa using q))
    apply Classical.byContradiction; intro bad
    have k : card C A (Sum.inr u : Center R W) x u = true := by simp [card,lc,d.graph.diag,xu]
    have w : card C A (Sum.inr u : Center R W) x y = true := by
      simpa [card,lc,ax,xoff,n] using bad
    exact e (l.2 x u y hx k w)
  have eq : A u = mark C := by
    funext i
    by_cases r : N C i
    · simp [all _ r,mark,r]
    simp [off i (Classical.byContradiction r),mark,r]
  exact ⟨fun _ => Iff.rfl,congrArg (flip A) eq⟩

theorem recover (d' : PairCross C B) (m : ∀ i : Named R, z i i = false)
    (h : Equal R C z A B) (support : ∀ x i, C x i = true → R i = true) :
    Ciso C C A B := by
  obtain ⟨x,_,_,hx,_⟩ := cross_pair d.graph d.stable d.mixed
  obtain ⟨v,hv⟩ : ∃ i, C x i = true := by
    by_contra bad
    exact hx (funext fun i => by simpa [nilC] using not_exists.mp bad i)
  let i : Named R := ⟨v,support _ _ hv⟩
  have eq : (fun u => C u i) = mark C := by
    funext u
    by_cases a : N C u
    · simp [mark,a,d.mono u x a hx,hx,i,hv]
    have l : C u = nilC := Classical.byContradiction a
    simp [mark,a,l,nilC]
  obtain ⟨q,f⟩ := pair_cards h
  obtain ⟨p,t,k⟩ := f (.inl i)
  have rel (u) : N C u ↔ N (paint C z B (q (.inl i))) (p u) := by
    refine (not_congr (marked_zero C i _ (m i) u)).symm.trans ?_
    exact not_congr (iff_of_eq (congrArg (fun c => c = nilC) (t u)))
  have ca : card C A (Sum.inl i) = flip A (mark C) := congrArg (flip A) eq
  rw [ca] at k
  obtain ⟨r,b⟩ := d'.read m _ (leaves_move d.leaves p rel k)
  rw [b] at k
  have fwd (u) := (rel u).trans (r _)
  refine ⟨p,?_,?_⟩
  · intro u
    by_cases y : N C u
    · exact d.mono _ _ y ((fwd u).mp y)
    have t1 : C u = nilC := Classical.byContradiction y
    have t2 : C (p u) = nilC := Classical.byContradiction (fun n => y ((fwd u).mpr n))
    exact t1.trans t2.symm
  intro u w
  have e := k u w
  have mv (l) : mark C l = mark C (p l) := by
    unfold mark
    exact decide_eq_decide.mpr (fwd l)
  simp only [flip,mv u,mv w,p.injective.ne_iff] at e
  exact Bool.xor_left_inj.mp e


end PairCross
end LC.Split

/-! ## UZTriad -/
namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}


structure Frame3 (C : W → Col V) (v x y : W) : Prop where
  nv : N C v
  ny : N C y
  same : C x = C v
  diff : C v ≠ C y
  vx : v ≠ x
  all : ∀ i, N C i → i = v ∨ i = x ∨ i = y

theorem Frame3.nx (t : Frame3 C v x y) : N C x := fun k => t.nv (t.same.symm.trans k)
theorem Frame3.vy (t : Frame3 C v x y) : v ≠ y := fun p => t.diff (congrArg C p)
theorem Frame3.xy (t : Frame3 C v x y) : x ≠ y := fun p => t.diff (t.same.symm.trans (congrArg C p))
theorem Frame3.swap (t : Frame3 C v x y) : Frame3 C x v y := by
  refine ⟨t.nx,t.ny,t.same.symm,fun p => t.diff (t.same.symm.trans p),t.vx.symm,?_⟩
  intro i h
  have := t.all i h
  tauto

theorem Frame3.single (t : Frame3 C v x y) (i : W) (e : C i = C y) : i = y := by
  rcases t.all i (fun h => t.ny (e.symm.trans h)) with j|j|j
  · rw [j] at e; exact (t.diff e).elim
  · rw [j,t.same] at e; exact (t.diff e).elim
  exact j

theorem Frame3.pair (t : Frame3 C v x y) (i : W) :
    C i = C v ↔ i = v ∨ i = x := by
  constructor
  · intro e
    rcases t.all i (fun h => t.nv (e.symm.trans h)) with j|j|j
    · exact .inl j
    · exact .inr j
    rw [j] at e
    exact (t.diff e.symm).elim
  rintro (rfl|rfl)
  · rfl
  exact t.same

variable [Fintype W] [Fintype V]

theorem frame (g : Simple A) (e : Stable C A) (mix : ¬Apart C A)
    (nm : ¬∀ i j, N C i → N C j → C i = C j)
    (nz : Fintype.card (Subtype (N C)) = 3) :
    ∃ v x y, Frame3 C v x y := by
  classical
  obtain ⟨v,x,_,nv,eq,_,ax,_⟩ := cross_pair g e mix
  have vx : v ≠ x := fun p => by rw [p,g.diag] at ax; contradiction
  have nx : N C x := fun q => nv (eq.trans q)
  have ex : ∃ y, N C y ∧ C v ≠ C y := by
    by_contra h
    apply nm; intro i j a b
    have f (l : W) (m : N C l) : C v = C l :=
      Classical.byContradiction (fun r => h ⟨l,m,r⟩)
    exact (f i a).symm.trans (f j b)
  obtain ⟨y,ny,diff⟩ := ex
  have vy : v ≠ y := fun p => diff (congrArg C p)
  have xy : x ≠ y := fun p => diff (eq.trans (congrArg C p))
  let s : Finset W := Finset.univ.filter (N C)
  rw [Fintype.card_subtype] at nz
  have t : ({v,x,y} : Finset W) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro i h
      rcases Finset.mem_insert.mp h with rfl|r
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv⟩
      rcases Finset.mem_insert.mp r with rfl|l
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nx⟩
      rw [Finset.mem_singleton.mp l]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ny⟩
    · simp [s,nz,vx,vy,xy]
  refine ⟨v,x,y,nv,ny,eq.symm,diff,vx,?_⟩
  intro i h
  have q : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [← t] at q
  simpa using q

theorem Frame3.mixed (t : Frame3 C v x y) (g : Simple A) (e : Stable C A) (mix : ¬Apart C A) :
    A v x = true := by
  obtain ⟨a,b,_,na,p,_,h,_⟩ := cross_pair g e mix
  have ab : a ≠ b := fun q => by rw [q,g.diag] at h; contradiction
  have s : C a = C v := by
    rcases t.all a na with q|q|q
    · rw [q]
    · rw [q,t.same]
    rw [q] at p
    exact (ab (q.trans (t.single b p.symm).symm)).elim
  have z := (t.pair a).mp s
  have k := (t.pair b).mp (p.symm.trans s)
  rcases z with rfl|rfl <;> rcases k with rfl|rfl
  · contradiction
  · exact h
  · rw [g.symm]; exact h
  contradiction

theorem Frame3.one (t : Frame3 C v x y) (g : Simple A) (e : Stable C A) (mix : ¬Apart C A) :
    neigh C A v nilC = 1 := by
  have h := t.mixed g e mix
  rw [local_balance e]
  have q (u : W) : (A v u = true ∧ C u = C v) ↔ u = x := by
    rw [t.pair]
    constructor
    · rintro ⟨l,a|b⟩
      · rw [a,g.diag] at l; contradiction
      exact b
    rintro rfl
    exact ⟨h,.inr rfl⟩
  classical
  simp only [neigh,q]
  simp

end LC.Split.Triad

/-! ## UZFreq -/
namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}

variable [Fintype W] [Fintype V] [DecidableEq W]

omit [DecidableEq W] in
theorem Frame3.ordinary (t : Frame3 C v x y) (g : Simple A) (e : Stable C A) :
    (∑ u, freq (pivotColors C A u) (C v)) + (A v y).toNat + (A x y).toNat =
      Fintype.card W * freq C (C v) := by
  classical
  have no : neigh C A y (addC (C y) (C v)) = 0 := by
    by_contra h
    obtain ⟨u,_,h⟩ := (neighbor_iff _ _).mp (Nat.pos_of_ne_zero h)
    have hn : N C u := fun q => t.diff ((zero_sum _ _).mp (h.symm.trans q)).symm
    rcases t.all u hn with rfl|rfl|rfl
    · exact moved t.ny _ h.symm
    · rw [t.same] at h
      exact moved t.ny _ h.symm
    rw [comm] at h
    exact moved t.nv _ h.symm
  have cnt : neigh C A y (C v) = (A v y).toNat + (A x y).toNat := by
    have f (i : W) : (if A y i = true ∧ C i = C v then (1:ℕ) else 0) =
        (if i = v then (A v y).toNat else 0) + (if i = x then (A x y).toNat else 0) := by
      by_cases a : i = v
      · subst i
        cases t' : A v y <;> simp [t.vx,g.symm y v,t']
      by_cases b : i = x
      · subst i
        cases t' : A x y <;> simp [a,t.same,g.symm y x,t']
      simp [t.pair,a,b]
    simp [neigh,f,Finset.sum_add_distrib]
  have main (i : W) : freq (pivotColors C A i) (C v) +
      (if i = y then (A v y).toNat + (A x y).toNat else 0) = freq C (C v) := by
    have s := transfer C A i (C v)
    by_cases a : i = y
    · subst i; rw [no,cnt] at s; simpa using s
    rw [if_neg a,add_zero]
    by_cases b : Z C i
    · rw [show C i = nilC from b,zzz] at s
      exact Nat.add_right_cancel s
    have c : C i = C v := (t.pair i).mpr (or_iff_not_imp_left.mpr
      (fun k => ((t.all i b).resolve_left k).resolve_right a))
    rw [←c,dup,←local_balance e] at s
    rw [←c]; exact Nat.add_right_cancel s
  have w := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => main i)
  simpa [Finset.sum_add_distrib,add_assoc] using w

theorem Frame3.incidence (t : Frame3 C v x y) (g : Simple A) (g' : Simple B)
    (e : Stable C A) (e' : Stable C B) (h : Equal R C d A B) :
    (A v y).toNat + (A x y).toNat = (B v y).toNat + (B x y).toNat := by
  let f := fun (D : W → Col V) (_ : Graph W) => freq D (C v)
  have o : Obs f := by
    rintro D E _ _ ⟨q,t,_⟩
    simp only [f,freq,t]
    exact Equiv.sum_comp q (fun i => if E i = C v then 1 else 0)
  have a : (∑ i, freq (pivotColors C A i) (C v)) = ∑ i, freq (pivotColors C B i) (C v) :=
    Nat.add_left_cancel (h _ o)
  have k := t.ordinary g e
  have l := t.ordinary g' e'
  omega

theorem aligned (t : Frame3 C v x y) (g : Simple A) (g' : Simple B)
    (e : Stable C A) (e' : Stable C B) (h : Equal R C d A B) :
    ∃ v' x', Frame3 C v' x' y ∧ C v = C v' ∧ A v y = B v' y ∧ A x y = B x' y ∧
      ((v = v' ∧ x = x') ∨ (v = x' ∧ x = v')) := by
  have w := t.incidence g g' e e' h
  have b (x : Bool) : x.toNat ≤ 1 := by cases x <;> simp
  have inj {p q : Bool} (a : p.toNat = q.toNat) : p = q := by
    have j (r : Bool) : r.toNat = 1 ↔ r = true := by cases r <;> simp
    exact Bool.eq_iff_iff.mpr (by rw [← j,← j,a])
  by_cases a : (A v y).toNat = (B v y).toNat
  · exact ⟨v,x,t,rfl,inj a,inj (by omega),.inl ⟨rfl,rfl⟩⟩
  have h1 := b (A v y)
  have h2 := b (A x y)
  have h3 := b (B v y)
  have h4 := b (B x y)
  exact ⟨x,v,t.swap,t.same.symm,inj (by omega),inj (by omega),.inr ⟨rfl,rfl⟩⟩

end LC.Split.Triad

/-! ## UZOne -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}


structure Single (C : W → Col V) (i : W) : Prop where
  atZero : C i = nilC
  unique : ∀ j, C j = nilC → j = i

omit [DecidableEq W] in
theorem single_of_one (zz : Fintype.card (Subtype (Z C)) = 1) :
    ∃ i, Single C i := by
  obtain ⟨u,t⟩ := Fintype.card_eq_one_iff.mp zz
  exact ⟨u,u.property,fun j h => congrArg Subtype.val (t ⟨j,h⟩)⟩

omit [Fintype V] [DecidableEq W] [Fintype W] in
theorem Single.off {i j : W} (s : Single C i) (a : N C j) : i ≠ j :=
  fun e => a ((congrArg C e).symm.trans s.atZero)

end LC.Split

namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}

variable [Fintype W] [Fintype V] [DecidableEq W] {v' x' : W}
omit [DecidableEq W] in
theorem point (s : Single C z) (t : Frame3 C v x y)
    (g : Simple A) (e : Stable C A) (mix : ¬Apart C A) : A v z = true := by
  obtain ⟨u,h,k⟩ := (neighbor_iff _ _).mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one (t.one g e mix).symm)
  rw [s.unique u k] at h
  exact h

theorem glue_one (q : Single C z) (s : Frame3 C v x y) (t : Frame3 C v' x' y)
    (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mix : ¬Apart C A) (back : ¬Apart C B)
    (j : C v = C v') (u : A v y = B v' y) (p : A x y = B x' y)
    (order : (v = v' ∧ x = x') ∨ (v = x' ∧ x = v')) : Ciso C C A B := by
  have er : ∃ l : Equiv.Perm W, l v = v' ∧ l x = x' ∧ l y = y ∧ l z = z := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Equiv.refl _,rfl,rfl,rfl,rfl⟩
    exact ⟨Equiv.swap v x,Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _,
      Equiv.swap_apply_of_ne_of_ne s.vy.symm s.xy.symm,
      Equiv.swap_apply_of_ne_of_ne (q.off s.nv) (q.off s.nx)⟩
  obtain ⟨l,lv,lx,ly,lz⟩ := er
  have all (i : W) : i = v ∨ i = x ∨ i = y ∨ i = z := by
    by_cases k : N C i
    · have := s.all i k; tauto
    exact .inr (.inr (.inr (q.unique i (Classical.byContradiction k))))
  refine ⟨l,?_,?_⟩
  · intro i
    rcases all i with rfl|rfl|rfl|rfl
    · rw [lv,j]
    · rw [lx,t.same,s.same,j]
    · rw [ly]
    rw [lz]
  have a : A v x = B (l v) (l x) := by rw [lv,lx,s.mixed g e mix,t.mixed g' e' back]
  have b : A v z = B (l v) (l z) := by
    rw [lv,lz,point q s g e mix,point q t g' e' back]
  have c : A x z = B (l x) (l z) := by
    rw [lx,lz,point q s.swap g e mix,point q t.swap g' e' back]
  have d : A y z = B (l y) (l z) := by
    rw [ly,lz,singleton_zero g e y s.single z q.atZero,singleton_zero g' e' y t.single z q.atZero]
  have u' : A v y = B (l v) (l y) := by rw [lv,ly,u]
  have p' : A x y = B (l x) (l y) := by rw [lx,ly,p]
  have diag (i : W) : A i i = B (l i) (l i) := by rw [g.diag,g'.diag]
  have rev {i j : W} (m : A i j = B (l i) (l j)) : A j i = B (l j) (l i) := by
    rw [g.symm,g'.symm,m]
  intro i k
  rcases all i with rfl|rfl|rfl|rfl
  · rcases all k with rfl|rfl|rfl|rfl
    · exact diag _
    · exact a
    · exact u'
    · exact b
  · rcases all k with rfl|rfl|rfl|rfl
    · exact rev a
    · exact diag _
    · exact p'
    · exact c
  · rcases all k with rfl|rfl|rfl|rfl
    · exact rev u'
    · exact rev p'
    · exact diag _
    · exact d
  · rcases all k with rfl|rfl|rfl|rfl
    · exact rev b
    · exact rev c
    · exact rev d
    · exact diag _

end LC.Split.Triad

namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}

theorem three_one_mixed (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mix : ¬Apart C A) (nm : ¬∀ i j, N C i → N C j → C i = C j)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B)
    (lo : 2 ≤ Fintype.card (Named R)) (nz : Fintype.card (Subtype (N C)) = 3)
    (zz : Fintype.card (Subtype (Z C)) = 1) : Ciso C C A B := by
  have back : ¬Apart C B := by
    obtain ⟨i⟩ : Nonempty (Named R) := Fintype.card_pos_iff.mp (by omega)
    exact fun u => mix (apart_transfer g' u e' m (fun F hf => (h F hf).symm) i)
  obtain ⟨v,x,y,t⟩ := Triad.frame g e mix nm nz
  obtain ⟨v',x',t',j,u,p,order⟩ := Triad.aligned t g g' e e' h
  obtain ⟨_,q⟩ := single_of_one zz
  exact Triad.glue_one q t t' g g' e e' mix back j u p order

end LC.Split

/-! ## UZActive -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V] {C D : W → Col V} {A B T : Graph W} {z x y i j k : W}
  {R : V → Bool} {d : V → Col V}


structure Base (C : W → Col V) (A : Graph W) (z : W) : Prop where
  single : Single C z
  graph : Simple A
  stable : Stable C A

def Outside (C : W → Col V) (A : Graph W) (x : W) :=
  ∃ u, N C u ∧ C u ≠ C x ∧ A x u = true

def Distinct (C : W → Col V) (A : Graph W) (y x : W) :=
  ∀ i, A y i = true → C i = C x → i = x

def Leaf (A : Graph W) (y x : W) := ∀ i, A y i = true → i = x

def Binary (C : W → Col V) :=
  ∀ i j k, N C i → N C j → N C k → C i ≠ C j → C k = C i ∨ C k = C j

namespace Base
variable (s : Base C A z)
include s

theorem count (x : W) : neigh C A x nilC = (A x z).toNat := by
  classical
  have v (j) : (if A x j = true ∧ C j = nilC then 1 else (0:ℕ)) =
      if j = z then (A x z).toNat else 0 := by
    by_cases h : j = z
    · subst j; cases e : A x z <;> simp [s.single.atZero,e]
    have k : C j ≠ nilC := fun t => h (s.single.unique _ t)
    simp [h,k]
  simp [neigh,v]

theorem on (b : A z x = true) : N C x := by
  intro h
  rw [s.single.unique _ h,s.graph.diag] at b
  contradiction

theorem partner (b : A z x = true) : ∃ y, C y = C x ∧ A x y = true := by
  have t := s.count x
  rw [local_balance s.stable,s.graph.symm x z,b] at t
  obtain ⟨y,u,c⟩ := (neighbor_iff _ _).mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one t.symm)
  exact ⟨y,c,u⟩

theorem active (same : C y = C x) (b : A x y = true) : A z x = true := by
  have f : 0 < neigh C A x (C x) :=
    (neighbor_iff _ _).mpr ⟨y,b,same⟩
  rw [←local_balance s.stable,s.count,s.graph.symm x z] at f
  by_contra p
  rw [Bool.eq_false_iff.mpr p] at f
  exact Nat.lt_irrefl 0 f

theorem unique (ni : C i = C x) (nj : C j = C x)
    (a : A x i = true) (b : A x j = true) : i = j := by
  classical
  by_contra t
  let f := fun k => if A x k = true ∧ C k = C x then 1 else (0:ℕ)
  have h := Finset.sum_le_sum_of_subset (f:=f) (Finset.subset_univ ({i,j} : Finset W))
  change _ ≤ neigh C A x (C x) at h
  rw [←local_balance s.stable,s.count,Finset.sum_pair t] at h
  cases u : A x z <;> simp [f,a,b,ni,nj,u] at h

theorem many (mix : ¬Apart C A) : ∃ x y, A z x = true ∧ A z y = true ∧ x ≠ y := by
  obtain ⟨x,y,_,_,c,_,a,_⟩ := cross_pair s.graph s.stable mix
  exact ⟨x,y,s.active c.symm a,s.active c ((s.graph.symm _ _).trans a),
    fun t => by rw [t,s.graph.diag] at a; contradiction⟩

variable [DecidableEq W]

/-- A same-coloured neighbour becomes the unique zero. In the new
card it sees exactly one neighbour of the old colour, the pivot. -/
theorem new_center (c : C y = C x) (a : A x y = true) :
    Distinct (pivotColors C A x) (lc A x) y x := by
  intro i h f
  have e : pivotColors C A x i = C x := by
    simpa [pivotColors,s.graph.diag] using f
  cases j : A x i
  · have t : C i = C x := by simpa [pivotColors,j] using e
    have b : A y i = true := by simpa [lc,j] using h
    exact s.unique (t.trans c.symm) c.symm b ((s.graph.symm _ _).trans a)
  have u : addC (C x) (C i) = C x := by simpa [pivotColors,j] using e
  have l := s.single.unique i (inj (C x) (u.trans (zz _).symm))
  have nx := s.on (s.active c a)
  have ny : N C y := fun t => nx (c.symm.trans t)
  have v := s.active c.symm ((s.graph.symm _ _).trans a)
  rw [l] at h
  simp [lc,s.graph.symm y z,s.graph.symm x z,v,s.active c a,a,(s.single.off ny).symm] at h

theorem new_leaf (c : C y = C x) (a : A x y = true)
    (hx : ¬Outside C A x) (hy : ¬Outside C A y) :
    Leaf (lc A x) y x := by
  intro i h
  apply s.new_center c a i h
  by_cases ni : N C i
  · cases t : A x i
    · have b : A y i = true := by simpa [lc,t] using h
      have ci : C i = C y := Classical.byContradiction (fun v => hy ⟨i,ni,v,b⟩)
      simp [pivotColors,t,s.graph.diag,ci,c]
    have ci : C i = C x := Classical.byContradiction (fun v => hx ⟨i,ni,v,t⟩)
    have eq := s.unique ci c t a
    rw [eq,(s.graph.lc_simple _).diag] at h
    contradiction
  rw [s.single.unique i (Classical.byContradiction ni)]
  simp [pivotColors,(s.graph.symm x z).trans (s.active c a),s.single.atZero,s.graph.diag]

end Base
end LC.Split.Anchor

/-! ## UZBinary -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V] {C D : W → Col V} {A B T : Graph W} {z x y i j k : W}
  {R : V → Bool} {d : V → Col V}


omit [Fintype W] [Fintype V] in
theorem different_move (p : Equiv.Perm W) (c : ∀ i, C i = D (p i))
    (e : ∀ i j, A i j = B (p i) (p j)) (l : Distinct C A y x) :
    Distinct D B (p y) (p x) := by
  intro i h a
  obtain ⟨u,rfl⟩ := p.surjective i
  rw [← e] at h
  rw [← c,← c] at a
  exact congrArg p (l u h a)

omit [Fintype W] [Fintype V] in
theorem leaf_move (p : Equiv.Perm W) (e : ∀ i j, A i j = B (p i) (p j))
    (l : Leaf A y x) : Leaf B (p y) (p x) := by
  intro i h
  obtain ⟨u,rfl⟩ := p.surjective i
  rw [← e] at h
  exact congrArg p (l u h)

theorem deficit (dual : Binary C) (nx : N C x) (nj : N C j) (l : C j ≠ C x)
    (a : A x j = true) : freq (pivotColors C A x) (C j) < freq C (C j) := by
  have no : neigh C A x (addC (C x) (C j)) = 0 := by
    by_contra e
    obtain ⟨i,_,p⟩ := (neighbor_iff _ _).mp (Nat.pos_of_ne_zero e)
    have ni : N C i := fun u => l ((zero_sum _ _).mp (p.symm.trans u)).symm
    rcases dual x j i nx nj ni l.symm with s|s
    · rw [s,comm] at p
      exact moved nj _ p.symm
    exact moved nx _ (p.symm.trans s)
  have h : 0 < neigh C A x (C j) := (neighbor_iff _ _).mpr ⟨_,a,rfl⟩
  have m := transfer C A x (C j)
  rw [no] at m
  omega

theorem deficit_center (dual : Binary C) (nx : N C x) (nj : N C j) (l : C j ≠ C x)
    (u : W) (e : Stable C B) (d : freq (pivotColors C B u) (C j) < freq C (C j)) :
    C u = C x := by
  have q := transfer C B u (C j)
  have nu : N C u := by
    intro r
    rw [show C u = nilC from r,zzz] at q
    omega
  rcases dual x j u nx nj nu l.symm with t|t
  · exact t
  rw [←t,dup,←local_balance e] at q
  rw [←t] at d
  omega

theorem freq_move (p : Equiv.Perm W) (f : ∀ i, C i = D (p i)) (c : Col V) :
    freq C c = freq D c := by
  classical
  simp only [freq,f]
  exact Equiv.sum_comp p (fun i => if D i = c then 1 else 0)

variable [DecidableEq W]

theorem no_marked (t : Base C B z) (l : Named R) (h : d l l = false)
    (zero : actColor C (d l) l y = nilC)
    (ed : flip B (fun i => C i l) y x = true)
    (u : Distinct (actColor C (d l) l) (flip B (fun i => C i l)) y x) : False := by
  have zy := t.single.unique _ ((marked_zero C _ _ h _).mp zero)
  subst y
  have same (i : W) : flip B (fun j => C j l) z i = B z i := by
    simp [flip,t.single.atZero,nilC]
  rw [same] at ed
  obtain ⟨k,f,a⟩ := t.partner ed
  have k0 := t.active f.symm ((t.graph.symm _ _).trans a)
  have c := u k ((same k).trans k0) (by simp [actColor,f])
  rw [c,t.graph.diag] at a
  contradiction

theorem center (t : Base C B z) (mix : ¬Apart C B) (v : W)
    (zero : pivotColors C B v y = nilC) (ed : lc B v y x = true)
    (u : Distinct (pivotColors C B v) (lc B v) y x)
    (e : C v = pivotColors C B v x ∨ Leaf (lc B v) y x) :
    v = x := by
  cases k : B v y
  · have yz : y = z := t.single.unique _ (by simpa [pivotColors,k] using zero)
    subst y
    have f (j : W) : lc B v z j = B z j := by simp [lc,k]
    rw [f] at ed
    rcases e with c|l
    · have vx : B v x = false := by
        by_contra h
        have b := Bool.eq_true_of_not_eq_false h
        have m : addC (C v) (C x) = C v := by simpa [pivotColors,b] using c.symm
        exact (t.on ed (inj _ (m.trans (zz _).symm))).elim
      have cx : C v = C x := by simpa [pivotColors,vx] using c
      obtain ⟨j,h,r⟩ := t.partner ed
      have vj : B v j = false := by
        by_contra a
        have b := t.active (h.trans cx.symm) (Bool.eq_true_of_not_eq_false a)
        rw [t.graph.symm,k] at b
        contradiction
      have zx := t.active h.symm ((t.graph.symm _ _).trans r)
      have jx := u j ((f j).trans zx) (by simp [pivotColors,h,vj,vx])
      rw [jx,t.graph.diag] at r
      contradiction
    obtain ⟨a,b,p,q,n⟩ := t.many mix
    exact (n ((l a ((f a).trans p)).trans (l b ((f b).trans q)).symm)).elim
  have h : lc B v y v = true := by simp [lc,t.graph.diag,t.graph.symm y v,k]
  rcases e with c|l
  · exact u v h (by simpa [pivotColors,t.graph.diag] using c)
  exact l v h

end LC.Split.Anchor

/-! ## UZDirect -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V] {C D : W → Col V} {A B T : Graph W} {z x y i j k : W}
  {R : V → Bool} {d : V → Col V}

variable [DecidableEq W]

omit [Fintype V] [Fintype W] in
theorem invert (g : Simple A) (h : Simple B) (p : Equiv.Perm W)
    (c : ∀ j, pivotColors C A x j = pivotColors C B (p x) (p j))
    (e : ∀ i j, lc A x i j = lc B (p x) (p i) (p j)) : Ciso C C A B := by
  have cx : C x = C (p x) := by simpa [pivotColors,g.diag,h.diag] using c x
  refine ⟨p,?_,?_⟩
  · intro i
    have eq := c i
    have row : A x i = B (p x) (p i) := by simpa [keep g,keep h] using e x i
    cases t : A x i
    · simpa [pivotColors,t,←row] using eq
    exact inj (C x) (by simpa [pivotColors,t,←row,←cx] using eq)
  intro i j
  have e' : Maps (fun _ => false) (lc A x) (lc B (p x)) p := ⟨by simp,e⟩
  simpa only [twice g,twice h] using (e'.complement x).2 i j

theorem direct (s : Base C A z) (t : Base C B z) (back : ¬Apart C B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (c : C y = C x) (a : A x y = true)
    (read : ∀ u, Ciso (pivotColors C A x) (pivotColors C B u) (lc A x) (lc B u) →
      C u = C x ∨ Leaf (lc A x) y x) :
    Ciso C C A B := by
  obtain ⟨q,g⟩ := pair_cards h
  obtain ⟨p,f,e⟩ := g (.inr x)
  let i := q (.inr x)
  change ∀ j, pivotColors C A x j = paint C d B i (p j) at f
  change ∀ j k, lc A x j k = card C B i (p j) (p k) at e
  have zero : paint C d B i (p y) = nilC := by
    rw [←f]
    simp [pivotColors,a,c]
  have reach : card C B i (p y) (p x) = true := by
    rw [←e,(s.graph.lc_simple _).symm,keep s.graph,a]
  have u := different_move p f e (s.new_center c a)
  generalize i = sel at f e zero reach u
  cases sel with
  | inl l => exact (no_marked t l (m l) zero reach u).elim
  | inr v =>
    have iso : Ciso (pivotColors C A x) (pivotColors C B v) (lc A x) (lc B v) :=
      ⟨p,f,e⟩
    have same : C v = pivotColors C B v (p x) ∨ Leaf (lc B v) (p y) (p x) := by
      rcases read v iso with w|w
      · left
        have col : pivotColors C A x x = pivotColors C B v (p x) := f x
        simpa [pivotColors,s.graph.diag] using (show C v = pivotColors C B v (p x) from
          w.trans ((show C x = pivotColors C A x x by simp [pivotColors,s.graph.diag]).trans col))
      exact .inr (leaf_move p e w)
    have k := center t back v zero reach u same
    subst v
    exact invert (x:=x) s.graph t.graph p f e

theorem external (s : Base C A z) (t : Base C B z) (back : ¬Apart C B)
    (dual : Binary C) (m : ∀ i : Named R, d i i = false)
    (h : Equal R C d A B) (c : C y = C x) (a : A x y = true) (ext : Outside C A x) :
    Ciso C C A B := by
  obtain ⟨j,nj,l,q⟩ := ext
  have nx := s.on (s.active c a)
  have drop := deficit dual nx nj l q
  apply direct s t back m h c a
  rintro u ⟨p,e,_⟩
  rw [freq_move p e] at drop
  exact .inl (deficit_center dual nx nj l u t.stable drop)

end LC.Split.Anchor

namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}

open Anchor

/-- A single zero and at most two nonzero colours. The argument does not
depend on an upper bound on the order or on the colour multiplicities. -/
theorem single_binary (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mix : ¬Apart C A) (dual : ∀ i j k, N C i → N C j → N C k → C i ≠ C j → C k = C i ∨ C k = C j)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B)
    (lo : 2 ≤ Fintype.card (Named R)) (zz : Fintype.card (Subtype (Z C)) = 1) :
    Ciso C C A B := by
  have back : ¬Apart C B := by
    obtain ⟨i⟩ : Nonempty (Named R) := Fintype.card_pos_iff.mp (by omega)
    exact fun u => mix (apart_transfer g' u e' m (fun F hf => (h F hf).symm) i)
  obtain ⟨u,f⟩ := single_of_one zz
  have s : Base C A u := ⟨f,g,e⟩
  have t : Base C B u := ⟨f,g',e'⟩
  obtain ⟨x,y,_,_,c,_,a,_⟩ := cross_pair g e mix
  by_cases tx : Outside C A x
  · exact external s t back dual m h c.symm a tx
  by_cases ty : Outside C A y
  · exact external s t back dual m h c ((g.symm _ _).trans a) ty
  exact direct s t back m h c.symm a (fun _ _ => .inr (s.new_leaf c.symm a tx ty))

end LC.Split

/-! ## LMGain -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure

theorem bit_le (v : Bool) : v.toNat ≤ 1 := by cases v <;> simp
theorem fl_le (A : Graph W) (a b c : W) : fl A a b c ≤ 2 :=
  Nat.add_le_add (bit_le _) (bit_le _)

theorem Side.plus (p : Side A B a b c d e) :
    cells A b c d e + fl B a b c = cells B b c d e + fl A a b c := by
  obtain ⟨l,r⟩ := p
  unfold cells
  simp only [fl] at *
  omega

theorem Side.symm (p : Side A B a b c d e) : Side B A a b c d e :=
  ⟨p.1.symm,p.2.symm⟩

theorem fall_add (k : ℕ) : fall (k+2) = fall k + 4*k + 2 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [fall,Nat.succ_eq_add_one]
    ring

theorem fall_le {m n : ℕ} (l : m ≤ n) : fall m ≤ fall n :=
  Nat.mul_le_mul l (Nat.sub_le_sub_right l _)

theorem row_gain (x y u v : ℕ)
    (t : u + y = v + x) (w : x ≤ y) (b : y ≤ 1) :
    fall (u+x) + 2 * (y-x) + (if v = 2 then 4 * (y-x) else 0) ≤ fall (v+y) := by
  by_cases z : x = y
  · have l : u = v := by omega
    simp [z,l]
  have l : u+x+2 = v+y := by omega
  rw [←l,fall_add]
  split <;> omega

theorem tri_le_cells (A : Graph W) (a b c d e : W) :
    blocks A a b c d e ≤ cells A b c d e := by
  have row (x : W) : rowtri A a x d e ≤ fl A x d e := by
    unfold rowtri fl
    calc
      _ ≤ 1 * ((A x d).toNat * 1 + (A x e).toNat * 1) :=
        Nat.mul_le_mul (bit_le _) (Nat.add_le_add (Nat.mul_le_mul_left _ (bit_le _))
          (Nat.mul_le_mul_left _ (bit_le _)))
      _ = _ := by simp
  exact Nat.add_le_add (row b) (row c)

theorem tri_le_flags (A : Graph W) (a b c d e : W) :
    blocks A a b c d e ≤ fl A a b c * fl A a d e := by
  have row (x : W) : rowtri A a x d e ≤ (A a x).toNat * fl A a d e := by
    apply Nat.mul_le_mul_left
    have u := Nat.mul_le_mul_right (A a d).toNat (bit_le (A x d))
    have v := Nat.mul_le_mul_right (A a e).toNat (bit_le (A x e))
    simpa [fl] using Nat.add_le_add u v
  unfold blocks
  rw [show fl A a b c = (A a b).toNat + (A a c).toNat from rfl,add_mul]
  exact Nat.add_le_add (row b) (row c)

theorem side_gain {r : ℕ}
    (s : Side A B a b c d e) (p : 0 < r) (w : fl B a b c = fl A a b c + r) :
    fall ((A a b).toNat + fl A b d e) + fall ((A a c).toNat + fl A c d e) +
      2*r + (if cells B b c d e = 4 then 4*r else 0) ≤
      fall ((B a b).toNat + fl B b d e) + fall ((B a c).toNat + fl B c d e) := by
  have xa := bit_le (A a b)
  have xb := bit_le (A a c)
  have ya := bit_le (B a b)
  have yb := bit_le (B a c)
  unfold fl at w
  have z := row_gain _ _ _ _ s.1 (by omega) ya
  have t := row_gain _ _ _ _ s.2 (by omega) yb
  rw [Nat.add_comm (A a b).toNat,Nat.add_comm (A a c).toNat,
    Nat.add_comm (B a b).toNat,Nat.add_comm (B a c).toNat]
  have l := fl_le B b d e
  have h := fl_le B c d e
  unfold cells
  by_cases vb : fl B b d e + fl B c d e = 4
  · rw [if_pos vb]
    rw [if_pos (show fl B b d e = 2 by omega)] at z
    rw [if_pos (show fl B c d e = 2 by omega)] at t
    omega
  rw [if_neg vb]
  omega

variable [Fintype W]
theorem Five.forks_gain {r : ℕ} (n : Five a b c d e)
    (g : Rect A b c d e) (g' : Rect B b c d e)
    (s : Side A B a b c d e) (t : Side A B a d e b c)
    (p : 0 < r) (w : fl B a b c = fl A a b c + r)
    (v : fl B a d e = fl A a d e + r) :
    forks A + 4*r + 4*(fl A a b c + fl A a d e) + 2 +
      2*(if cells B b c d e = 4 then 4*r else 0) ≤ forks B := by
  have u := side_gain s p w
  have j := side_gain t p v
  rw [cells_rot g'.toSimple] at j
  have k := fall_le (show fl A a b c + fl A a d e + 2 ≤ fl B a b c + fl B a d e by omega)
  rw [fall_add] at k
  simp only [forks,n.sum,n.degree_a g.toSimple,n.degree_a g'.toSimple,
    n.degree_b g,n.degree_b g',n.degree_c g,n.degree_c g',
    n.rot.degree_b g.rot,n.rot.degree_b g'.rot,n.rot.degree_c g.rot,n.rot.degree_c g'.rot]
  omega

theorem Five.ordinary_gain [DecidableEq W] {r : ℕ} (n : Five a b c d e)
    (g : Rect A b c d e) (g' : Rect B b c d e)
    (s : Side A B a b c d e) (t : Side A B a d e b c)
    (p : 0 < r) (w : fl B a b c = fl A a b c + r)
    (v : fl B a d e = fl A a d e + r) :
    ordinary A < ordinary B := by
  have u := ordinary_count g.toSimple
  have j := ordinary_count g'.toSimple
  rw [n.size,n.total_mass g,n.cycles g] at u
  rw [n.size,n.total_mass g',n.cycles g'] at j
  have gain := n.forks_gain g g' s t p w v
  have plus := s.plus
  have fa := fl_le B a b c
  have fb := fl_le B a d e
  have h := tri_le_cells B a b c d e
  have l := tri_le_flags B a b c d e
  have sup : cells B b c d e ≤ 4 := Nat.add_le_add (fl_le _ _ _ _) (fl_le _ _ _ _)
  by_cases low : fl B a b c ≤ 1
  · have prod := Nat.mul_le_mul low fb
    omega
  by_cases low' : fl B a d e ≤ 1
  · have prod := Nat.mul_le_mul fa low'
    omega
  by_cases full : cells B b c d e = 4
  · rw [if_pos full] at gain
    omega
  rw [if_neg full] at gain
  omega

end LC.LM

/-! ## LMBalance -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure
variable [Fintype W] [DecidableEq W] [Fintype V] {R : V → Bool} {Z : V → V → Bool}

omit [Fintype V] in
theorem Grid.mark_gain {r : ℕ} (h : Grid C a b c d e)
    (g : Rect A b c d e) (g' : Rect B b c d e)
    (w : fl B a b c = fl A a b c + r) (v : fl B a d e = fl A a d e + r)
    (s : cells B b c d e = cells A b c d e + r)
    (i : V) : mass (flip A (fun x => C x i)) ≤ mass (flip B (fun x => C x i)) := by
  have p := flip_count g.toSimple (fun x => C x i)
  have q := flip_count g'.toSimple (fun x => C x i)
  rw [h.fixed_inside g,h.toFive.total_mass g] at p
  rw [h.fixed_inside g',h.toFive.total_mass g',w,v,s] at q
  have n : C a i = (C b i ^^ C d i) := congrFun h.link.symm i
  rw [n] at p q
  cases u : C b i <;> cases t : C d i <;>
    simp only [u,t,Bool.true_xor,Bool.false_xor,Bool.not_true,Bool.not_false,
      Bool.toNat_true,Bool.toNat_false,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at p q <;>
    omega

theorem Grid.no_increase (h : Grid C a b c d e) (g : Rect A b c d e) (g' : Rect B b c d e)
    (m : AlignedRows C A B) (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    fl B a b c ≤ fl A a b c := by
  let r := fl B a b c - fl A a b c
  by_contra bad
  have p : 0 < r := by unfold r; omega
  have w : fl B a b c = fl A a b c + r := by unfold r; omega
  have s := h.side g.toSimple g'.toSimple m
  have q := h.rot.side g.toSimple g'.toSimple m
  have a1 := s.plus
  have a2 := q.plus
  rw [cells_rot g.toSimple,cells_rot g'.toSimple] at a2
  have v : fl B a d e = fl A a d e + r := by omega
  have c' : cells B b c d e = cells A b c d e + r := by omega
  have ol := h.toFive.ordinary_gain g g' s q p w v
  have ml := Finset.sum_le_sum (s:=Finset.univ) (fun i : Named R => fun _ =>
    h.mark_gain g g' w v c' i)
  have eq := score_mass t
  omega

structure Balanced (C : W → V → Bool) (A B : Graph W) (a b c d e : W) : Prop where
  shape : Grid C a b c d e
  left : Rect A b c d e
  right : Rect B b c d e
  pr : Proper C A
  pr' : Proper C B
  aligned : AlignedRows C A B
  rsum : fl A a b c = fl B a b c
  csum : fl A a d e = fl B a d e
  total : cells A b c d e = cells B b c d e

theorem Grid.to_balanced (h : Grid C a b c d e) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    Balanced C A B a b c d e := by
  have ga := h.geom p g
  have gb := h.geom p' g'
  have t' : ∀ F, Obs F → Score R C Z B F = Score R C Z A F := fun F o => (t F o).symm
  have m' : AlignedRows C B A := fun x => (m x).symm
  have rs := Nat.le_antisymm (h.no_increase gb ga m' t') (h.no_increase ga gb m t)
  have cs := Nat.le_antisymm (h.rot.no_increase gb.rot ga.rot m' t') (h.rot.no_increase ga.rot gb.rot m t)
  have u := (h.side g g' m).plus
  exact ⟨h,ga,gb,p,p',m,rs,cs,by omega⟩

namespace Balanced
variable (l : Balanced C A B a b c d e)
include l

omit [DecidableEq W] in
theorem symm : Balanced C B A a b c d e :=
  ⟨l.shape,l.right,l.left,l.pr',l.pr,fun x => (l.aligned x).symm,l.rsum.symm,l.csum.symm,l.total.symm⟩

omit [DecidableEq W] in
theorem rot : Balanced C A B a d e b c :=
  ⟨l.shape.rot,l.left.rot,l.right.rot,l.pr,l.pr',l.aligned,l.csum,l.rsum,
    by rw [cells_rot l.left.toSimple,cells_rot l.right.toSimple,l.total]⟩

omit [DecidableEq W] in
theorem mass_eq : mass A = mass B := by
  rw [l.shape.toFive.total_mass l.left,l.shape.toFive.total_mass l.right,l.rsum,l.csum,l.total]

theorem fixed (i : V) : mass (flip A (fun x => C x i)) = mass (flip B (fun x => C x i)) := by
  have u := flip_count l.left.toSimple (fun x => C x i)
  have v := flip_count l.right.toSimple (fun x => C x i)
  rw [l.shape.fixed_inside l.left,l.rsum,l.csum,l.total,l.mass_eq] at u
  rw [l.shape.fixed_inside l.right] at v
  omega

theorem ordinary_eq (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    ordinary A = ordinary B := by
  have eq := score_mass t
  simp only [l.fixed] at eq
  exact Nat.add_left_cancel eq
end Balanced
end LC.LM

/-! ## LMTie -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure
variable [Fintype W]
theorem Five.pivot_inside (h : Five a b c d e) (g : Rect A b c d e) :
    inside A (A b) = 2 * rowtri A a b d e := by
  simp only [inside,h.sum,g.diag,
    g.symm b a,g.symm c a,g.symm d a,g.symm e a,g.symm c b,g.symm d b,g.symm e b,g.symm d c,g.symm e c,g.symm e d,
    g.bc0,g.de0,Bool.false_and,Bool.and_false,bit_mul,Bool.toNat_false,
    Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,rowtri]
  ring

omit [Fintype W] in
theorem Five.swap_rows (h : Five a b c d e) : Five a c b d e :=
  ⟨h.ac,h.ab,h.ad,h.ae,h.bc.symm,h.cd,h.ce,h.bd,h.be,h.de,
    fun i => by have t := h.all i; tauto⟩

omit [Fintype W] in
theorem Grid.swap_rows (h : Grid C a b c d e) : Grid C a c b d e :=
  ⟨h.toFive.swap_rows,h.row ▸ h.aa,h.ad',h.row ▸ h.bd',h.row.symm,h.col,
    by rw [←h.row,h.link],h.nz⟩

omit [Fintype W] in
theorem Rect.swap_rows (g : Rect A b c d e) : Rect A c b d e :=
  ⟨g.toSimple,(g.symm _ _).trans g.bc0,g.de0⟩

variable [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

noncomputable def inspect (h : (V → Bool) → ℕ) (c : W → V → Bool) (A : Graph W) : ℕ := by
  classical
  exact if freq c = h then mass A else 0

omit [DecidableEq W] in
theorem inspect_obs (h : (V → Bool) → ℕ) : Obs (inspect (W:=W) h) := by
  classical
  rintro u v X Y ⟨p,m,t⟩
  have eq : freq u = freq v := by
    funext c
    simp only [freq,m]
    exact Equiv.sum_comp p (fun i => if v i = c then 1 else 0)
  have d (i : W) : deg X i = deg Y (p i) := wt_eq p (t i)
  have ma : mass X = mass Y := by
    simp only [mass,d]
    exact Equiv.sum_comp p (deg Y)
  simp [inspect,ma,eq]

omit [DecidableEq W] in
theorem Grid.postA (h : Grid C a b c d e) (g : Simple A)
    (x : W) (s : C x = C b) :
    freq (pivotColors C A x) (C a) + (A a x).toNat =
    freq C (C a) + fl A x d e := by
  have t := transfer C A x (C a)
  have u : addC (C x) (C a) = C d := by rw [s,←h.link,cancel]
  simpa only [u,nb_single h.single,h.nb_col,g.symm x a] using t

namespace Balanced
variable (l : Balanced C A B a b c d e)
include l

omit [DecidableEq W] in
theorem swap_rows : Balanced C A B a c b d e := by
  refine ⟨l.shape.swap_rows,l.left.swap_rows,l.right.swap_rows,l.pr,l.pr',l.aligned,?_,l.csum,?_⟩
  · have eq := l.rsum; unfold fl at *; omega
  have eq := l.total; unfold cells at *; omega

theorem pivot_eq (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (u : W) (unique : ∀ x, freq (pivotColors C A x) = freq (pivotColors C A u) → x = u) :
    mass (lc A u) = mass (lc B u) := by
  classical
  let m := freq (pivotColors C A u)
  have eq := t _ (inspect_obs m)
  have fixed (i : Named R) :
      inspect m (actColor C (Z i) i) (flip A (fun x => C x i)) =
      inspect m (actColor C (Z i) i) (flip B (fun x => C x i)) := by
    simp only [inspect,l.fixed]
  simp only [Score,fixed] at eq
  have z := Nat.add_left_cancel eq
  have e (x : W) : freq (pivotColors C A x) = m ↔ x = u :=
    ⟨unique _,fun i => by rw [i]⟩
  have be (x : W) : freq (pivotColors C B x) = m ↔ x = u := by
    rw [←l.aligned x,e]
  simpa [inspect,be,e] using z

theorem force_tie (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (i : A a b = false) (j : B a b = true) (k : fl A b d e = 1) :
    fl A c d e = 1 + (A a c).toNat := by
  have h := l.shape
  have g := l.left
  have g' := l.right
  have post := h.postA g.toSimple b rfl
  rw [i,k] at post
  by_contra bad
  have uq (x) (f : freq (pivotColors C A x) = freq (pivotColors C A b)) : x = b := by
    by_cases eq : C x = C b
    · rcases (h.row_iff x).mp eq with l|l
      · exact l
      subst x
      have p := h.postA g.toSimple c h.row.symm
      rw [f] at p
      simp only [Bool.toNat_false] at post
      omega
    have z := h.line.rigid l.pr l.pr h.nz f.symm (Ne.symm eq)
    rw [z] at post
    simp at post
  have h1 := l.pivot_eq t b uq
  have h2 := (h.side g.toSimple g'.toSimple l.aligned).1
  have k' : fl B b d e = 2 := by rw [i,j,k] at h2; simpa using h2.symm
  have a1 : B b d = true ∧ B b e = true := by
    unfold fl at k'
    have s := bit_le (B b d)
    have w := bit_le (B b e)
    have r : (B b d).toNat = 1 := by omega
    have f : (B b e).toNat = 1 := by omega
    constructor
    · cases v : B b d <;> simp [v] at r ⊢
    cases v : B b e <;> simp [v] at f ⊢
  have pa := flip_count g.toSimple (A b)
  have pb := flip_count g'.toSimple (B b)
  change mass (lc A b) + 2 * inside A (A b) = mass A + fall (deg A b) at pa
  change mass (lc B b) + 2 * inside B (B b) = mass B + fall (deg B b) at pb
  rw [h.toFive.pivot_inside g,h.toFive.degree_b g,i,k,l.mass_eq,h1] at pa
  rw [h.toFive.pivot_inside g',h.toFive.degree_b g',j,k'] at pb
  simp only [fall,Bool.toNat_true,Bool.toNat_false,rowtri,i,j,a1.1,a1.2,
    Nat.zero_mul,Nat.one_mul,Nat.zero_add] at pa pb
  omega

end Balanced
end LC.LM

/-! ## PMZFan -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V]
  {C : W → Col V} {A B : Graph W} {o x y b c : W}
  {R : V → Bool} {d : V → Col V}

structure Fan (C : W → Col V) (o x y b c : W) : Prop extends LM.Five o x y b c where
  same : C y = C x
  point : N C x
  left : N C b
  right : N C c
  bx : C b ≠ C x
  cx : C c ≠ C x
  diff : C b ≠ C c

namespace Fan
variable (f : Fan C o x y b c)
include f

omit [Fintype W] [Fintype V] in
theorem row : Fan C o y x b c :=
  ⟨f.toFive.swap_rows,f.same.symm,fun t => f.point (f.same.symm.trans t),f.left,f.right,
   fun h => f.bx (h.trans f.same),fun h => f.cx (h.trans f.same),f.diff⟩

omit [Fintype W] [Fintype V] in
theorem col : Fan C o x y c b :=
  ⟨f.toFive.rot.swap_rows.rot,f.same,f.point,f.right,f.left,f.cx,f.bx,f.diff.symm⟩

theorem other (t : Base C B o) (u : W) (edge : B o u = true) : u = x ∨ u = y := by
  have loner (v w : W) (n : N C v) (a : C v ≠ C x) (diff : C v ≠ C w)
      (cover : ∀ i, i = o ∨ i = x ∨ i = y ∨ i = v ∨ i = w) : B o v = false := by
    rw [t.graph.symm]
    apply singleton_zero t.graph t.stable v _ o t.single.atZero
    intro i h
    rcases cover i with j|j|j|j|j
    · rw [j,t.single.atZero] at h; exact (n h.symm).elim
    · rw [j] at h; exact (a h.symm).elim
    · rw [j,f.same] at h; exact (a h.symm).elim
    · exact j
    rw [j] at h; exact (diff h.symm).elim
  rcases f.all u with j|j|j|j|j
  · rw [j,t.graph.diag] at edge; contradiction
  · exact .inl j
  · exact .inr j
  · rw [j,loner b c f.left f.bx f.diff f.all] at edge; contradiction
  rw [j,loner c b f.right f.cx f.diff.symm f.col.all] at edge; contradiction

variable [DecidableEq W]

theorem equal_rows (s : Base C A o) (t : Base C B o) (back : ¬Apart C B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (a : A x y = true) (l : A x b = A y b) (r : A x c = A y c) :
    Ciso C C A B := by
  apply direct s t back m h f.same a
  intro _ _
  right
  intro i edge
  rcases f.all i with j|j|j|j|j
  · rw [j] at edge
    simp [lc,s.graph.symm y o,s.graph.symm x o,s.active f.same a,
      s.active f.same.symm ((s.graph.symm _ _).trans a),a,f.ac.symm] at edge
  · exact j
  · rw [j,(s.graph.lc_simple _).diag] at edge; contradiction
  · simp [j,lc,f.cd,a,l] at edge
  simp [j,lc,f.ce,a,r] at edge

theorem opposite_rows (s : Base C A o) (t : Base C B o) (back : ¬Apart C B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (a : A x y = true) (l : A x b ≠ A y b) (r : A x c ≠ A y c) :
    Ciso C C A B := by
  apply direct s t back m h f.same a
  rintro u ⟨p,colors,edges⟩
  left
  by_contra bad
  have zero : pivotColors C B u (p y) = nilC := by
    rw [←colors]; simp [pivotColors,a,f.same]
  have quiet : B u o = false := by
    rw [t.graph.symm]
    by_contra hit
    rcases f.other t u (Bool.eq_true_of_not_eq_false hit) with e|e
    · exact bad (congrArg C e)
    exact bad ((congrArg C e).trans f.same)
  have pz : p y = o := by
    cases e : B u (p y)
    · exact t.single.unique _ (by simpa [pivotColors,e] using zero)
    have q : C u = C (p y) := (zero_sum _ _).mp (by simpa [pivotColors,e] using zero)
    rw [t.graph.symm,t.active q.symm e] at quiet
    contradiction
  have two (j) (e : lc A x y j = true) : p j = x ∨ p j = y := by
    rw [edges,pz] at e
    exact f.other t _ (by simpa [lc,quiet] using e)
  have step (j) (n : y ≠ j) (v : A x j ≠ A y j) : lc A x y j = true := by
    simp [lc,n,a,Ne.symm v]
  have ux := two x (by rw [(s.graph.lc_simple _).symm,keep s.graph,a])
  have ub := two b (step _ f.cd l)
  have uc := two c (step _ f.ce r)
  have k := p.injective.ne f.bd
  have q := p.injective.ne f.be
  have w := p.injective.ne f.de
  have sub : ({p x,p b,p c} : Finset W) ⊆ {x,y} := by
    simp [Finset.insert_subset_iff,ux,ub,uc]
  have cnt := Finset.card_le_card sub
  simp [k,q,w,f.bc] at cnt

end Fan
end LC.Split.Anchor

/-! ## UZExternal -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V] {C D : W → Col V} {A B T : Graph W} {z x y i j k : W}
  {R : V → Bool} {d : V → Col V}


theorem outside_delta (e : Stable C A) (j : W) (hit : A x j = true)
    (nx : N C x) (nj : N C j) (diff : C j ≠ C x)
    (only : ∀ w, N C w → C w ≠ C x → A x w = true → w = j) :
    delta C (pivotColors C A x) (C j) < 0 ∧
    ∀ b, 0 < delta C (pivotColors C A x) b → b = addC (C x) (C j) := by
  constructor
  · have no : neigh C A x (addC (C x) (C j)) = 0 := by
      by_contra a
      obtain ⟨w,t,v⟩ := (neighbor_iff _ _).mp (Nat.pos_of_ne_zero a)
      have nw : N C w := fun r => diff ((zero_sum _ _).mp (v.symm.trans r)).symm
      have q : C w ≠ C x := by
        intro l
        rw [l,comm] at v
        exact moved nj _ v.symm
      rw [only w nw q t] at v
      exact moved nx _ v.symm
    have f : 0 < neigh C A x (C j) := (neighbor_iff _ _).mpr ⟨j,hit,rfl⟩
    have u := transfer C A x (C j)
    rw [no] at u
    unfold delta cnt
    omega
  intro b positive
  have f : freq C b < freq (pivotColors C A x) b := by
    unfold delta cnt at positive; omega
  have r := transfer C A x b
  obtain ⟨w,t,v⟩ := (neighbor_iff (A:=A) (C:=C) (addC (C x) b) x).mp (by omega)
  have nw : N C w := by
    intro m
    have xb : C x = b := (zero_sum _ _).mp (v.symm.trans m)
    rw [←xb,dup,← local_balance e] at r
    rw [←xb] at f
    omega
  have q : C w ≠ C x := by
    intro l
    have y := inj (C x) (v.symm.trans (l.trans (zz _).symm))
    rw [y,e] at f
    omega
  rw [only w nw q t] at v
  rw [v,cancel]

variable [DecidableEq W]

/-- The colour shift of a single exterior neighbour has exactly
one positive coordinate, forcing the colour of the inverse centre. -/
theorem singleton_external (s : Base C A z) (t : Base C B z) (back : ¬Apart C B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (c : C y = C x) (a : A x y = true) (nj : N C j) (diff : C j ≠ C x)
    (hit : A x j = true)
    (only : ∀ w, N C w → C w ≠ C x → A x w = true → w = j) :
    Ciso C C A B := by
  obtain ⟨neg,pos⟩ := outside_delta s.stable j hit (s.on (s.active c a)) nj diff only
  apply direct s t back m h c a
  rintro u ⟨p,g,_⟩
  have eq (b : Col V) : delta C (pivotColors C A x) b = delta C (pivotColors C B u) b := by
    unfold delta cnt; rw [freq_move p g]
  have a1 := shift C B u (C j)
  rw [← eq,← eq] at a1
  have a2 := pos (addC (C u) (C j)) (by omega)
  rw [comm (C u),comm (C x)] at a2
  exact .inl (inj _ a2)

end LC.Split.Anchor

/-! ## PMZEnd -/
namespace LC.Split.Anchor
open ZM
variable {W V : Type} [Fintype W] [Fintype V]
  {C : W → Col V} {A B : Graph W} {o x y b c : W}
  {R : V → Bool} {d : V → Col V}

omit [Fintype W] [Fintype V] in
theorem third (bad : ¬ Binary C) (x : W) :
    ∃ b c, N C b ∧ N C c ∧ C b ≠ C x ∧ C c ≠ C x ∧ C b ≠ C c := by
  have first : ∃ b, N C b ∧ C b ≠ C x := by
    by_contra h
    push_neg at h
    exact bad (fun i _ k ni _ nk _ => .inl ((h k nk).trans (h i ni).symm))
  obtain ⟨b,nb,bx⟩ := first
  by_contra no
  have cover (u : W) (nu : N C u) : C u = C x ∨ C u = C b := by
    by_cases e : C u = C x
    · exact .inl e
    exact .inr (Classical.byContradiction fun t => no ⟨b,u,nb,nu,bx,e,Ne.symm t⟩)
  apply bad
  intro i j k ni nj nk ne
  rcases cover i ni with l|l <;> rcases cover j nj with r|r
  · exact (ne (l.trans r.symm)).elim
  · rw [l,r]; exact cover k nk
  · rw [l,r]; exact (cover k nk).symm
  exact (ne (l.trans r.symm)).elim

theorem fan_of [DecidableEq W] (k : Fintype.card W ≤ 5) (s : Base C A o) (bad : ¬ Binary C)
    (same : C y = C x) (a : A x y = true) : ∃ b c, Fan C o x y b c := by
  have nx := s.on (s.active same a)
  have ny : N C y := fun h => nx (same.symm.trans h)
  have xy : x ≠ y := by intro e; rw [e,s.graph.diag] at a; contradiction
  obtain ⟨b,c,nb,nc,bx,cx,bc⟩ := third bad x
  refine ⟨b,c,?_,same,nx,nb,nc,bx,cx,bc⟩
  exact LM.Five.from_card k (s.single.off nx) (s.single.off ny) (s.single.off nb)
    (s.single.off nc) xy (ne_of_apply_ne C bx.symm) (ne_of_apply_ne C cx.symm)
    (ne_of_apply_ne C (by rw [same]; exact bx.symm))
    (ne_of_apply_ne C (by rw [same]; exact cx.symm)) (ne_of_apply_ne C bc)

namespace Fan
variable [DecidableEq W] (f : Fan C o x y b c)
  (s : Base C A o) (t : Base C B o) (back : ¬Apart C B)
  (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
  (a : A x y = true)
include f s t back m h a

theorem one (l : A x b = true) (r : A x c = false) : Ciso C C A B := by
  apply singleton_external s t back m h f.same a f.left f.bx l
  intro w nw wx hit
  rcases f.all w with j|j|j|j|j
  · exact (s.single.off nw j.symm).elim
  · exact (wx (congrArg C j)).elim
  · exact (wx ((congrArg C j).trans f.same)).elim
  · exact j
  rw [j,r] at hit; contradiction

theorem constant_row (bad : ¬Ciso C C A B) : A x b = A x c := by
  by_contra v
  cases l : A x b <;> rw [l] at v
  · exact bad (f.col.one s t back m h a (Bool.eq_true_of_not_eq_false (Ne.symm v)) l)
  exact bad (f.one s t back m h a l (Bool.eq_false_iff.mpr (Ne.symm v)))

theorem solve : Ciso C C A B := by
  by_contra bad
  have l := f.constant_row s t back m h a bad
  have r := f.row.constant_row s t back m h ((s.graph.symm _ _).trans a) bad
  by_cases w : A x b = A y b
  · exact bad (f.equal_rows s t back m h a w (l.symm.trans (w.trans r)))
  exact bad (f.opposite_rows s t back m h a w (by rwa [←l,←r]))

end Fan

variable [DecidableEq W]

theorem single_step (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mix : ¬Apart C A) (back : ¬Apart C B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (lo : 2 ≤ Fintype.card (Named R)) (zz : Fintype.card (Subtype (Z C)) = 1)
    (k : Fintype.card W ≤ 5) : Ciso C C A B := by
  by_cases v : Binary C
  · exact single_binary g g' e e' mix v m h lo zz
  obtain ⟨o,i⟩ := single_of_one zz
  have s : Base C A o := ⟨i,g,e⟩
  obtain ⟨x,y,_,_,p,_,a,_⟩ := cross_pair g e mix
  obtain ⟨_,_,f⟩ := fan_of k s v p.symm a
  exact f.solve s ⟨i,g',e'⟩ back m h a

end LC.Split.Anchor

/-! ## UZAxes -/
namespace LC.Shift
variable {W : Type} [Fintype W] [DecidableEq W] {A B : Graph W}
  {v x y z w v' x' y' z' w' : W}

def position (v x y z v' x' y' z' w' i : W) :=
    if i = v then v' else if i = x then x' else if i = y then y' else if i = z then z' else w'

theorem Axis.coords (s : Axis v x y z w) (a b c d e : W) :
    position v x y z a b c d e v = a ∧
    position v x y z a b c d e x = b ∧
    position v x y z a b c d e y = c ∧
    position v x y z a b c d e z = d ∧
    position v x y z a b c d e w = e := by
  simp [position,Ne.symm s.vx,Ne.symm s.vy,Ne.symm s.vz,Ne.symm s.vw,Ne.symm s.xy,Ne.symm s.xz,Ne.symm s.xw,Ne.symm s.yz,Ne.symm s.yw,Ne.symm s.zw]

theorem Axis.positions (s : Axis v x y z w) (t : Axis v' x' y' z' w') :
    ∃ q : Equiv.Perm W, q v = v' ∧ q x = x' ∧ q y = y' ∧ q z = z' ∧ q w = w' := by
  let f := position v x y z v' x' y' z' w'
  let g := position v' x' y' z' v x y z w
  obtain ⟨a,b,c,d,e⟩ := s.coords v' x' y' z' w'
  obtain ⟨h,i,j,k,l⟩ := t.coords v x y z w
  have left : Function.LeftInverse g f := by
    intro u
    rcases s.cases u with rfl|rfl|rfl|rfl|rfl <;> simp only [f,g,a,b,c,d,e,h,i,j,k,l]
  have right : Function.RightInverse g f := by
    intro u
    rcases t.cases u with rfl|rfl|rfl|rfl|rfl <;> simp only [f,g,a,b,c,d,e,h,i,j,k,l]
  exact ⟨⟨f,g,left,right⟩,a,b,c,d,e⟩

theorem Axis.map_edges (s : Axis v x y z w) (g : Simple A) (h : Simple B)
    (q : Equiv.Perm W)
    (evx : A v x = B (q v) (q x))
    (evy : A v y = B (q v) (q y))
    (evz : A v z = B (q v) (q z))
    (evw : A v w = B (q v) (q w))
    (exy : A x y = B (q x) (q y))
    (exz : A x z = B (q x) (q z))
    (exw : A x w = B (q x) (q w))
    (eyz : A y z = B (q y) (q z))
    (eyw : A y w = B (q y) (q w))
    (ezw : A z w = B (q z) (q w)) :
    ∀ i j, A i j = B (q i) (q j) := by
  have diag (i : W) : A i i = B (q i) (q i) := by rw [g.diag,h.diag]
  have rev {i j : W} (e : A i j = B (q i) (q j)) : A j i = B (q j) (q i) := by
    rw [g.symm,h.symm,e]
  intro i j
  rcases s.cases i with rfl|rfl|rfl|rfl|rfl
  · rcases s.cases j with rfl|rfl|rfl|rfl|rfl
    · exact diag _
    · exact evx
    · exact evy
    · exact evz
    · exact evw
  · rcases s.cases j with rfl|rfl|rfl|rfl|rfl
    · exact rev evx
    · exact diag _
    · exact exy
    · exact exz
    · exact exw
  · rcases s.cases j with rfl|rfl|rfl|rfl|rfl
    · exact rev evy
    · exact rev exy
    · exact diag _
    · exact eyz
    · exact eyw
  · rcases s.cases j with rfl|rfl|rfl|rfl|rfl
    · exact rev evz
    · exact rev exz
    · exact rev eyz
    · exact diag _
    · exact ezw
  · rcases s.cases j with rfl|rfl|rfl|rfl|rfl
    · exact rev evw
    · exact rev exw
    · exact rev eyw
    · exact rev ezw
    · exact diag _

end LC.Shift

/-! ## UZLayout -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] {v x y z w : W} {C : W → Col V} {A : Graph W}

structure Layout (C : W → Col V) (v x y z w : W) : Prop extends Axis v x y z w where
  nv : N C v
  cx : C x = C v
  cy : C y = C v
  cz : C z = nilC
  cw : C w = nilC

theorem Layout.nx (s : Layout C v x y z w) : N C x := fun e => s.nv (s.cx.symm.trans e)
theorem Layout.ny (s : Layout C v x y z w) : N C y := fun e => s.nv (s.cy.symm.trans e)

theorem Layout.swapZ (s : Layout C v x y z w) : Layout C v x y w z :=
  ⟨s.toAxis.zwSwap,s.nv,s.cx,s.cy,s.cw,s.cz⟩
theorem Layout.swapY (s : Layout C v x y z w) : Layout C v y x z w :=
  ⟨s.toAxis.xySwap,s.nv,s.cy,s.cx,s.cz,s.cw⟩
theorem Layout.swapV (s : Layout C v x y z w) : Layout C x v y z w :=
  ⟨⟨s.card,s.vx.symm,s.xy,s.xz,s.xw,s.vy,s.vz,s.vw,s.yz,s.yw,s.zw⟩,
    s.nx,s.cx.symm,s.cy.trans s.cx.symm,s.cz,s.cw⟩

variable [Fintype V] [DecidableEq W]

theorem initial (mono : ∀ i j, N C i → N C j → C i = C j)
    (nz : Fintype.card (Subtype (N C)) = 3) (zz : Fintype.card (Subtype (Z C)) = 2) :
    ∃ v x y z w, Layout C v x y z w := by
  have t := Fintype.card_congr (Equiv.sumCompl (Z C))
  rw [Fintype.card_sum,zz,nz] at t
  rw [Fintype.card_subtype] at nz zz
  obtain ⟨v,x,y,vx,vy,xy,m⟩ := Finset.card_eq_three.mp nz
  obtain ⟨z,w,zw,n⟩ := Finset.card_eq_two.mp zz
  have a (i : W) : N C i ↔ i = v ∨ i = x ∨ i = y := by
    have e := congrArg (fun s : Finset W => i ∈ s) m; simpa using iff_of_eq e
  have b (i : W) : Z C i ↔ i = z ∨ i = w := by
    have e := congrArg (fun s : Finset W => i ∈ s) n; simpa using iff_of_eq e
  have nv := (a v).mpr (by simp)
  have nx := (a x).mpr (by simp)
  have ny := (a y).mpr (by simp)
  have cz := (b z).mpr (by simp)
  have cw := (b w).mpr (by simp)
  have ne (i j : W) (h : N C i) (q : Z C j) : i ≠ j :=
    fun r => h ((congrArg C r).trans q)
  exact ⟨v,x,y,z,w,⟨t.symm,vx,vy,ne _ _ nv cz,ne _ _ nv cw,xy,ne _ _ nx cz,
    ne _ _ nx cw,ne _ _ ny cz,ne _ _ ny cw,zw⟩, nv,mono _ _ nx nv,mono _ _ ny nv,cz,cw⟩

theorem Layout.balance (s : Layout C v x y z w) (g : Simple A) (e : Stable C A) :
    bit (A v z) + bit (A v w) = bit (A v x) + bit (A v y) := by
  have t := congrArg (fun n : ℕ => (n : ℤ)) (local_balance e v)
  have sum (f : W → ℕ) : ∑ i, f i = f v + (f x + (f y + (f z + f w))) := by
    rw [s.toAxis.full]
    simp [s.vx,s.vy,s.vz,s.vw,s.xy,s.xz,s.xw,s.yz,s.yw,s.zw]
  have conv (a : Bool) : (if a then 1 else (0:ℕ)) = a.toNat := by cases a <;> rfl
  have ne : C v ≠ nilC := s.nv
  simpa [neigh,sum,g.diag,s.cx,s.cy,s.cz,s.cw,ne,Ne.symm ne,conv,bit] using t

theorem Layout.balX (s : Layout C v x y z w) (g : Simple A) (e : Stable C A) :
    bit (A x z) + bit (A x w) = bit (A v x) + bit (A x y) := by
  simpa only [g.symm x v] using s.swapV.balance g e

theorem Layout.balY (s : Layout C v x y z w) (g : Simple A) (e : Stable C A) :
    bit (A y z) + bit (A y w) = bit (A v y) + bit (A x y) := by
  simpa only [g.symm y v,g.symm y x] using s.swapY.swapV.balance g e

inductive Kind
  | empty
  | edge (b : Bool)
  | path (b : Bool)
  | clique

structure Template where
  vx : Bool
  vy : Bool
  xy : Bool
  vz : Bool
  vw : Bool
  xz : Bool
  xw : Bool
  yz : Bool
  yw : Bool

def form : Kind → Template
  | .empty => ⟨false,false,false,false,false,false,false,false,false⟩
  | .edge b => ⟨true,false,false,b,!b,true,false,false,false⟩
  | .path b => ⟨true,true,false,true,true,true,false,b,!b⟩
  | .clique => ⟨true,true,true,true,true,true,true,true,true⟩

structure Shape (C : W → Col V) (A : Graph W) (k : Kind) (v x y z w : W) : Prop where
  coords : Layout C v x y z w
  a : A v x = (form k).vx
  b : A v y = (form k).vy
  c : A x y = (form k).xy
  d : A v z = (form k).vz
  e : A v w = (form k).vw
  f : A x z = (form k).xz
  g : A x w = (form k).xw
  h : A y z = (form k).yz
  i : A y w = (form k).yw

def Canon (C : W → Col V) (A : Graph W) := ∃ k v x y z w, Shape C A k v x y z w
end LC.Split.Monochrome

/-! ## UZCanon -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {v x y z w : W} {C : W → Col V} {A B : Graph W} {R : V → Bool} {d : V → Col V}
  {k : Kind}


theorem none {a b : Bool} (e : bit a + bit b = 0) : a = false ∧ b = false := by
  have := bit_nonneg a
  have := bit_nonneg b
  exact ⟨bit_zero _ (by omega),bit_zero _ (by omega)⟩

theorem double {a b : Bool} (e : bit a + bit b = 2) : a = true ∧ b = true := by
  have t : bit a ≤ 1 := by cases a <;> simp
  have s : bit b ≤ 1 := by cases b <;> simp
  constructor
  · by_contra h
    rw [Bool.eq_false_iff.mpr h,bit_f] at e
    omega
  by_contra h
  rw [Bool.eq_false_iff.mpr h,bit_f] at e
  omega

theorem alternate {a b : Bool} (e : bit a + bit b = 1) : b = !a := by
  apply Bool.eq_iff_iff.mpr
  have b1 (v : Bool) : v = true ↔ bit v = 1 := by cases v <;> simp
  rw [b1,b1,bit_not]
  omega

/-- Normalise the two zero vertices by making z the neighbour of the
one-valent endpoint x of the nonzero graph. -/
theorem segment (s : Layout C v x y z w) (g : Simple A) (e : Stable C A)
    (a : A v x = true) (c : A x y = false) (f : A x z = true) : Canon C A := by
  have hv := s.balance g e
  have hx := s.balX g e
  have hy := s.balY g e
  simp only [a,c,f,bit_t,bit_f,add_zero] at hv hx hy
  have xw : A x w = false := bit_zero _ (by omega)
  cases t : A v y
  · rw [t,bit_f] at hv hy
    obtain ⟨yz,yw⟩ := none hy
    exact ⟨.edge (A v z),v,x,y,z,w,s,a,t,c,rfl,alternate (by simpa using hv),f,xw,yz,yw⟩
  rw [t,bit_t] at hv hy
  obtain ⟨vz,vw⟩ := double hv
  exact ⟨.path (A y z),v,x,y,z,w,s,a,t,c,vz,vw,f,xw,rfl,alternate hy⟩

theorem endpoint (s : Layout C v x y z w) (g : Simple A) (e : Stable C A)
    (a : A v x = true) (c : A x y = false) : Canon C A := by
  by_cases f : A x z = true
  · exact segment s g e a c f
  have hx := s.balX g e
  simp only [a,c,Bool.eq_false_iff.mpr f,bit_t,bit_f,add_zero,zero_add] at hx
  have xw : A x w = true := by
    by_contra k; rw [Bool.eq_false_iff.mpr k,bit_f] at hx; omega
  exact segment s.swapZ g e a c xw

theorem has_edge (s : Layout C v x y z w) (g : Simple A) (e : Stable C A)
    (a : A v x = true) : Canon C A := by
  by_cases c : A x y = true
  · by_cases b : A v y = true
    · have t := s.balance g e
      have u := s.balX g e
      have f := s.balY g e
      simp only [a,b,c,bit_t] at t u f
      obtain ⟨vz,vw⟩ := double t
      obtain ⟨xz,xw⟩ := double u
      obtain ⟨yz,yw⟩ := double f
      exact ⟨.clique,v,x,y,z,w,s,a,b,c,vz,vw,xz,xw,yz,yw⟩
    exact endpoint s.swapV g e ((g.symm _ _).trans a) (Bool.eq_false_iff.mpr b)
  exact endpoint s g e a (Bool.eq_false_iff.mpr c)

theorem classify (s : Layout C v x y z w) (g : Simple A) (e : Stable C A) :
    Canon C A := by
  by_cases a : A v x = true
  · exact has_edge s g e a
  by_cases b : A v y = true
  · exact has_edge s.swapY g e b
  by_cases c : A x y = true
  · exact has_edge s.swapV.swapY g e c
  have t := s.balance g e
  have u := s.balX g e
  have f := s.balY g e
  have p := Bool.eq_false_iff.mpr a
  have q := Bool.eq_false_iff.mpr b
  have r := Bool.eq_false_iff.mpr c
  simp only [p,q,r,bit_f,add_zero] at t u f
  obtain ⟨vz,vw⟩ := none t
  obtain ⟨xz,xw⟩ := none u
  obtain ⟨yz,yw⟩ := none f
  exact ⟨.empty,v,x,y,z,w,s,p,q,r,vz,vw,xz,xw,yz,yw⟩

end LC.Split.Monochrome

/-! ## UZScore -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {v x y z w : W} {C : W → Col V} {A B : Graph W} {R : V → Bool} {d : V → Col V}
  {k : Kind}

noncomputable def flag (C : W → Col V) (x : W) : Bool := decide (Z C x)

omit [Fintype W] [DecidableEq W] in
@[simp] theorem flag_iff (C : W → Col V) (x : W) : flag C x = true ↔ Z C x :=
  decide_eq_true_iff

omit [Fintype W] [DecidableEq W] in
theorem flag_nonzero (h : N C x) : flag C x = false :=
  Bool.eq_false_iff.mpr (fun t => h ((flag_iff _ _).mp t))

omit [Fintype W] [DecidableEq W] in
theorem flag_change (mono : ∀ i j, N C i → N C j → C i = C j)
    (A : Graph W) (u i : W) :
    flag (pivotColors C A u) i =
      (if flag C u then flag C i else flag C i ^^ A u i) := by
  by_cases h : Z C u
  · have t : C u = nilC := h
    simp [flag_iff,h,flag,Z,pivotColors,t]
  have p := flag_nonzero h
  rw [p,if_neg Bool.false_ne_true]
  cases s : A u i
  · simp [flag,Z,pivotColors,s]
  by_cases m : Z C i
  · have t : C i = nilC := m
    simp [flag,Z,pivotColors,s,t,show C u ≠ nilC from h]
  have t := mono u i h m
  have q : C i ≠ nilC := m
  simp [flag,Z,pivotColors,s,t,q]

/-- Degree sum of zero-coloured vertices plus t times twice the edge count
of the zero-coloured subgraph. -/
def stat (t : ℤ) (p : W → Bool) (T : Graph W) :=
  ∑ i, ∑ j, bit (p i) * bit (T i j) * (1 + t * bit (p j))

omit [DecidableEq W] in
theorem stat_inv {D : W → Col V} (h : Ciso C D A B) (t : ℤ) :
    stat t (flag C) A = stat t (flag D) B := by
  obtain ⟨p,c,g⟩ := h
  have m (i : W) : flag C i = flag D (p i) := by simp [flag,Z,c]
  unfold stat
  simp only [m,g]
  conv_rhs => rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← Equiv.sum_comp p]

theorem stat_fixed (t : ℤ) (u : Named R) (m : d u u = false) :
    stat t (flag (actColor C (d u) u)) (flip A (fun i => C i u)) = stat t (flag C) A := by
  have f : flag (actColor C (d u) u) = flag C := by
    funext i
    exact Bool.eq_iff_iff.mpr (by rw [flag_iff,flag_iff]; exact marked_zero _ _ _ m _)
  rw [f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases h : flag C i
  · simp
  have z : C i = nilC := (flag_iff _ _).mp h
  simp [flip,z,nilC]

noncomputable def localSum (t : ℤ) (C : W → Col V) (A : Graph W) :=
  ∑ u, stat t (flag (pivotColors C A u)) (lc A u)

noncomputable def total (t r : ℤ) (C : W → Col V) (A : Graph W) :=
  r * stat t (flag C) A + localSum t C A

theorem total_eq (m : ∀ i : Named R, d i i = false)
    (h : Equal R C d A B) (t : ℤ) :
    total t (Fintype.card (Named R)) C A = total t (Fintype.card (Named R)) C B := by
  obtain ⟨p,e⟩ := pair_cards h
  have k : (∑ i : Center R W, stat t (flag (paint C d A i)) (card C A i)) =
      ∑ i : Center R W, stat t (flag (paint C d B i)) (card C B i) := by
    conv_rhs => rw [← Equiv.sum_comp p]
    exact Finset.sum_congr rfl (fun i _ => stat_inv (e i) _)
  simp only [Fintype.sum_sum_type,paint,card,fun i => stat_fixed (A:=A) (C:=C) t i (m i),
    fun i => stat_fixed (A:=B) (C:=C) t i (m i),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
  exact k
end LC.Split.Monochrome

/-! ## UZTable -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {v x y z w : W} {C : W → Col V} {A B : Graph W} {R : V → Bool} {d : V → Col V}
  {k : Kind}


def zeroCount (r e : ℤ) : Kind → ℤ
  | .empty => r * e + 5 * e
  | .edge b => r * e + 2 - 2 * bit b + 3 * e
  | .path _ => r * e + 3 + 2 * e
  | .clique => r * e + 2 * e

def zeroDegree (r e : ℤ) : Kind → ℤ
  | .empty => 2 * r * e + 10 * e
  | .edge b => 2 * r * e + 2 * r + 14 - 6 * bit b + 10 * e
  | .path b => 2 * r * e + 4 * r + 24 - 2 * bit b + 6 * e
  | .clique => 2 * r * e + 6 * r + 18 - 2 * e

set_option maxRecDepth 9000
set_option maxHeartbeats 16000000
theorem Shape.measured (u : Shape C A k v x y z w) (g : Simple A)
    (mono : ∀ i j, N C i → N C j → C i = C j) (t r : ℤ) :
    total t r C A = zeroDegree r (bit (A z w)) k + 2 * t * zeroCount r (bit (A z w)) k := by
  have l := u.coords
  have s := l.toAxis
  have fv := flag_nonzero l.nv
  have fx := flag_nonzero l.nx
  have fy := flag_nonzero l.ny
  have fz := (flag_iff C z).mpr l.cz
  have fw := (flag_iff C w).mpr l.cw
  cases k
  all_goals
    simp only [total,localSum,stat, flag_change mono, fv,fx,fy,fz,fw,if_pos,if_neg,
      Bool.false_eq_true, ↓reduceIte, zeroDegree,zeroCount,u.a,u.b,u.c,u.d,u.e,u.f,u.g,u.h,u.i,form,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
    ring_nf
  all_goals
    simp only [bit_sq,bit_cube,bit_fourth,bit_fifth,bit_sixth]
    ring

end LC.Split.Monochrome

/-! ## UZDistinct -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {v x y z w : W} {C : W → Col V} {A B : Graph W} {R : V → Bool} {d : V → Col V}
  {k : Kind}


private theorem bMax (a : Bool) : bit a ≤ 1 := by cases a <;> simp
private theorem bEq {a b : Bool} (h : bit a = bit b) : a = b := by
  have yes (q : Bool) : q = true ↔ bit q = 1 := by cases q <;> simp
  exact Bool.eq_iff_iff.mpr (by rw [yes,yes,h])

theorem sep (r : ℤ) (l : 2 ≤ r) (a : Bool) (k : Kind) :
    a = true ↔ 4 ≤ zeroCount r (bit a) k := by
  cases k with
  | empty => cases a <;> simp [zeroCount]; omega
  | edge b =>
    have := bit_nonneg b
    have := bMax b
    cases a <;> simp [zeroCount] <;> omega
  | path b => cases a <;> simp [zeroCount]; omega
  | clique => cases a <;> simp [zeroCount]; omega

/-- The first statistic determines the edge between the two zero
vertices by majority. For its fixed value, the two statistics
separate all four structural families and their attachments. -/
theorem distinguish (r : ℤ) (l : 2 ≤ r) (a b : Bool) (k j : Kind)
    (c : zeroCount r (bit a) k = zeroCount r (bit b) j)
    (d : zeroDegree r (bit a) k = zeroDegree r (bit b) j) :
    a = b ∧ k = j := by
  have e : a = b := Bool.eq_iff_iff.mpr (by rw [sep r l a k,sep r l b j,c])
  subst b
  refine ⟨rfl,?_⟩
  have h := bMax a
  have h' := bit_nonneg a
  have zero (q : Kind) :
      q = .empty ↔ zeroDegree r (bit a) q = 2*r*bit a + 10*bit a := by
    cases q with
    | empty => simp [zeroDegree]
    | edge t => have := bMax t; simp [zeroDegree]; omega
    | path t => have := bMax t; simp [zeroDegree]; omega
    | clique => simp [zeroDegree]; omega
  have full (q : Kind) :
      q = .clique ↔ zeroCount r (bit a) q = r*bit a + 2*bit a ∧
        zeroDegree r (bit a) q = 2*r*bit a + 6*r + 18 - 2*bit a := by
    cases q with
    | empty => simp [zeroCount,zeroDegree]; omega
    | edge t => have := bit_nonneg t; have := bMax t; simp [zeroCount,zeroDegree]; omega
    | path t => simp [zeroCount,zeroDegree]
    | clique => simp [zeroCount,zeroDegree]
  have u : k = .empty ↔ j = .empty := by rw [zero,zero,d]
  have v : k = .clique ↔ j = .clique := by rw [full,full,c,d]
  by_cases z : k = .empty
  · exact z.trans (u.mp z).symm
  by_cases w : k = .clique
  · exact w.trans (v.mp w).symm
  have types (q : Kind) (t : q ≠ .empty) (s : q ≠ .clique) :
      (∃ x, q = .edge x) ∨ ∃ x, q = .path x := by
    cases q with
    | edge x => exact .inl ⟨_,rfl⟩
    | path x => exact .inr ⟨_,rfl⟩
    | _ => contradiction
  rcases types k z w with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases types j (mt u.mpr z) (mt v.mpr w) with ⟨y,rfl⟩|⟨y,rfl⟩
  all_goals
    have x0 := bit_nonneg x
    have x1 := bMax x
    have y0 := bit_nonneg y
    have y1 := bMax y
    simp only [zeroDegree] at d
    first | exact congrArg _ (bEq (a:=x) (b:=y) (by omega)) | omega

theorem identify {j : Kind} {v' x' y' z' w' : W}
    (t : Shape C A k v x y z w) (u : Shape C B j v' x' y' z' w')
    (g : Simple A) (g' : Simple B)
    (mono : ∀ i j, N C i → N C j → C i = C j)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (lo : 2 ≤ Fintype.card (Named R)) :
    A z w = B z' w' ∧ k = j := by
  have a := total_eq m h 0
  have b := total_eq m h 1
  rw [t.measured g mono,u.measured g' mono] at a b
  simp only [zero_mul,mul_zero,add_zero,zero_add,mul_one] at a b
  exact distinguish (Fintype.card (Named R)) (by omega) _ _ _ _ (by omega) a
end LC.Split.Monochrome

/-! ## UZ -/
namespace LC.Split.Monochrome
open ZM Shift
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {v x y z w : W} {C : W → Col V} {A B : Graph W} {R : V → Bool} {d : V → Col V}
  {k : Kind}


omit [Fintype V] in
theorem Glue {v' x' y' z' w' : W}
    (a : Shape C A k v x y z w) (b : Shape C B k v' x' y' z' w')
    (g : Simple A) (h : Simple B)
    (mono : ∀ i j, N C i → N C j → C i = C j) (e : A z w = B z' w') :
    Ciso C C A B := by
  have s := a.coords
  have t := b.coords
  obtain ⟨q,qv,qx,qy,qz,qw⟩ := s.toAxis.positions t.toAxis
  refine ⟨q,?_,?_⟩
  · intro i
    rcases s.toAxis.cases i with rfl | rfl | rfl | rfl | rfl
    · rw [qv]; exact mono _ _ s.nv t.nv
    · rw [qx]; exact mono _ _ s.nx t.nx
    · rw [qy]; exact mono _ _ s.ny t.ny
    · rw [qz,s.cz,t.cz]
    rw [qw,s.cw,t.cw]
  apply s.toAxis.map_edges g h q
  · rw [qv,qx,a.a,b.a]
  · rw [qv,qy,a.b,b.b]
  · rw [qv,qz,a.d,b.d]
  · rw [qv,qw,a.e,b.e]
  · rw [qx,qy,a.c,b.c]
  · rw [qx,qz,a.f,b.f]
  · rw [qx,qw,a.g,b.g]
  · rw [qy,qz,a.h,b.h]
  · rw [qy,qw,a.i,b.i]
  · rw [qz,qw,e]

end LC.Split.Monochrome

namespace LC.Split
open ZM Monochrome
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}

theorem three_two_same (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mono : ∀ x y, N C x → N C y → C x = C y)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B)
    (lo : 2 ≤ Fintype.card (Named R)) (nz : Fintype.card (Subtype (N C)) = 3)
    (zz : Fintype.card (Subtype (Z C)) = 2) : Ciso C C A B := by
  obtain ⟨v,x,y,u,w,s⟩ := initial mono nz zz
  obtain ⟨k,_,_,_,_,_,a⟩ := classify s g e
  obtain ⟨j,_,_,_,_,_,b⟩ := classify s g' e'
  obtain ⟨t,rfl⟩ := identify a b g g' mono m h lo
  exact Glue a b g g' mono t

end LC.Split

/-! ## UZAttach -/
namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}

variable [Fintype W] [Fintype V] [DecidableEq W]

structure Two (C : W → Col V) (A : Graph W) (v x y z w : W) : Prop where
  axes : Axis v x y z w
  tri : Frame3 C v x y
  cz : C z = nilC
  cw : C w = nilC
  a : A v x = true
  b : A v z = true
  c : A v w = false
  d : A x w = !A x z
  e : A y z = false
  f : A y w = false

theorem attach (t : Frame3 C v x y) (g : Simple A) (e : Stable C A) (mix : ¬Apart C A)
    (zz : Fintype.card (Subtype (Z C)) = 2) :
    ∃ z w, Two C A v x y z w := by
  have u := t.one g e mix
  have i := t.swap.one g e mix
  obtain ⟨z,vz,cz⟩ := (neighbor_iff _ _).mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one u.symm)
  obtain ⟨w,cw,zw⟩ : ∃ w, Z C w ∧ z ≠ w := by
    have p : 1 < Fintype.card (Subtype (Z C)) := by omega
    obtain ⟨a,b,h⟩ := Fintype.one_lt_card_iff.mp p
    by_cases l : z = a.val
    · exact ⟨b,b.property,fun s => h (Subtype.ext (l.symm.trans s))⟩
    exact ⟨a,a.property,l⟩
  have ne {l j : W} (a : N C l) (b : Z C j) : l ≠ j := fun q => a ((congrArg C q).trans b)
  have order : Fintype.card W = 5 := by
    have un : (Finset.univ : Finset W) = {v,x,y,z,w} := by
      ext j
      by_cases k : Z C j
      · rcases two_exhaust zz cz cw zw j k with a|a <;> simp [a]
      rcases t.all j k with a|a|a <;> simp [a]
    rw [←Finset.card_univ,un]
    simp [t.vx,t.vy,t.xy,ne t.nv cz,ne t.nv cw,ne t.nx cz,ne t.nx cw,ne t.ny cz,ne t.ny cw,zw]
  have s : Axis v x y z w := ⟨order,t.vx,t.vy,ne t.nv cz,ne t.nv cw,t.xy,ne t.nx cz,
    ne t.nx cw,ne t.ny cz,ne t.ny cw,zw⟩
  have sum (f : W → ℕ) : ∑ j, f j = f v + (f x + (f y + (f z + f w))) := by
    rw [s.full]; simp [s.vx,s.vy,s.vz,s.vw,s.xy,s.xz,s.xw,s.yz,s.yw,s.zw]
  have q (j : W) : (neigh C A j nilC : ℤ) = bit (A j z) + bit (A j w) := by
    have conv (a : Bool) : (if a then 1 else (0:ℕ)) = a.toNat := by cases a <;> rfl
    simp [neigh,sum,cz,show C w = nilC from cw,show C x ≠ nilC from t.nx,
      show C v ≠ nilC from t.nv,show C y ≠ nilC from t.ny,bit,conv]
  have p := q v
  have k := q x
  rw [u,vz,bit_t] at p
  rw [i] at k
  exact ⟨z,w,s,t,cz,cw,t.mixed g e mix,vz,bit_zero _ (by omega),Monochrome.alternate (by omega),
    singleton_zero g e y t.single z cz,singleton_zero g e y t.single w cw⟩

end LC.Split.Triad

/-! ## UZObservable -/
namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}

open Monochrome
variable [Fintype W] [Fintype V] [DecidableEq W]
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

omit [Fintype W] [DecidableEq W] in
theorem pivot_flag (C : W → Col V) (A : Graph W) (i j : W) :
    flag (pivotColors C A i) j = (if A i j then decide (C i = C j) else flag C j) := by
  apply Bool.eq_iff_iff.mpr
  cases h : A i j <;> simp [flag,Z,pivotColors,h,zero_sum]

/-- The two active centres have a zero edge on their cards exactly when
their attachments are distinct. All other centres preserve the zero edge. -/
theorem Two.table (u : Two C A v x y z w) (g : Simple A) (r : ℤ) :
    total 1 r C A - total 0 r C A =
      2 * ((r + 3) * bit (A z w) + 2 * (1 - bit (A x z))) := by
  have s := u.axes
  have t := u.tri
  have h : C v ≠ nilC := t.nv
  have j : C y ≠ nilC := t.ny
  have f0 : flag C v = false := flag_nonzero t.nv
  have f1 : flag C x = false := flag_nonzero t.nx
  have f2 : flag C y = false := flag_nonzero t.ny
  have f3 := (flag_iff C z).mpr u.cz
  have f4 := (flag_iff C w).mpr u.cw
  have cast (x : Bool) : (if x then false else true) = !x := by cases x <;> rfl
  simp only [cast,total,localSum,stat,pivot_flag,f0,f1,f2,f3,f4,t.same,u.cz,u.cw,h,j,
      Ne.symm h,Ne.symm j,t.diff,Ne.symm t.diff,if_pos,if_neg,Bool.false_eq_true,
      ↓reduceIte,ite_self,decide_eq_true_eq,u.a,u.b,u.c,u.d,u.e,u.f,
      s.sum_int,lc,g.diag,s.vx,Ne.symm s.vx,g.symm x v,s.vy,Ne.symm s.vy,g.symm y v,s.vz,Ne.symm s.vz,g.symm z v,s.vw,Ne.symm s.vw,g.symm w v,
      s.xy,Ne.symm s.xy,g.symm y x,s.xz,Ne.symm s.xz,g.symm z x,s.xw,Ne.symm s.xw,g.symm w x,
      s.yz,Ne.symm s.yz,g.symm z y,s.yw,Ne.symm s.yw,g.symm w y,
      s.zw,Ne.symm s.zw,g.symm w z,
      ne_eq, not_false_eq_true, decide_true, decide_false,not_true_eq_false,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_xor,Bool.xor_false,
      Bool.true_xor,Bool.xor_true,Bool.not_false,Bool.not_true,Bool.xor_self,Bool.not_not,bit_not,bit_and,bit_xor,bit_t,bit_f,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  ring_nf
  simp only [bit_sq,bit_cube,bit_fourth,bit_fifth,bit_sixth]
  ring

end LC.Split.Triad

/-! ## UZMixed -/
namespace LC.Split.Triad
open ZM Shift
variable {W V : Type} {v x y z w : W} {C : W → Col V} {A B : Graph W}
  {R : V → Bool} {d : V → Col V}

open Monochrome
variable [Fintype W] [Fintype V] [DecidableEq W]
variable {v' x' z' w' : W}
theorem Two.read (s : Two C A v x y z w) (t : Two C B v' x' y z' w')
    (g : Simple A) (g' : Simple B)
    (m : ∀ i : Named R, d i i = false) (h : Equal R C d A B)
    (lo : 2 ≤ Fintype.card (Named R)) :
    A z w = B z' w' ∧ A x z = B x' z' := by
  let r : ℤ := Fintype.card (Named R)
  have a := s.table g r
  rw [total_eq m h,total_eq m h,t.table g' r] at a
  have b (p : Bool) : bit p ≤ 1 := by cases p <;> simp
  have l := b (A x z)
  have j := b (B x' z')
  have i := bit_nonneg (A x z)
  have k := bit_nonneg (B x' z')
  have rr : 2 ≤ r := by unfold r; omega
  have edge : A z w = B z' w' := by
    by_contra n
    have neq : bit (A z w) ≠ bit (B z' w') := by
      intro e
      apply n
      have one (p : Bool) : p = true ↔ bit p = 1 := by cases p <;> simp
      exact Bool.eq_iff_iff.mpr (by rw [one,one,e])
    have strict (t u : ℤ) (l : t < u) : (r+3)*t+5 ≤ (r+3)*u := by
      have t1 : (r+3)*(t+1) ≤ (r+3)*u := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add,mul_one] at t1
      omega
    rcases lt_or_gt_of_ne neq with o|o
    · have := strict _ _ o; omega
    · have := strict _ _ o; omega
  rw [edge] at a
  have one (p : Bool) : p = true ↔ bit p = 1 := by cases p <;> simp
  refine ⟨edge,Bool.eq_iff_iff.mpr ?_⟩
  rw [one,one]; omega

omit [Fintype V] in
theorem Two.iso (s : Two C A v x y z w) (t : Two C B v' x' y z' w')
    (g : Simple A) (g' : Simple B)
    (j : C v = C v') (u : A v y = B v' y) (p : A x y = B x' y)
    (q : A z w = B z' w') (e : A x z = B x' z') : Ciso C C A B := by
  obtain ⟨l,lv,lx,ly,lz,lw⟩ := s.axes.positions t.axes
  refine ⟨l,?_,?_⟩
  · intro i
    rcases s.axes.cases i with rfl|rfl|rfl|rfl|rfl
    · rw [lv,j]
    · rw [lx,t.tri.same,s.tri.same,j]
    · rw [ly]
    · rw [lz,s.cz,t.cz]
    rw [lw,s.cw,t.cw]
  apply s.axes.map_edges g g' l
  · rw [lv,lx,s.a,t.a]
  · rw [lv,ly,u]
  · rw [lv,lz,s.b,t.b]
  · rw [lv,lw,s.c,t.c]
  · rw [lx,ly,p]
  · rw [lx,lz,e]
  · rw [lx,lw,s.d,t.d,e]
  · rw [ly,lz,s.e,t.e]
  · rw [ly,lw,s.f,t.f]
  · rw [lz,lw,q]

end LC.Split.Triad

namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}

theorem three_two_mixed (g : Simple A) (g' : Simple B) (e : Stable C A) (e' : Stable C B)
    (mix : ¬Apart C A) (nm : ¬∀ i j, N C i → N C j → C i = C j)
    (m : ∀ i : Named R, z i i = false) (h : Equal R C z A B)
    (lo : 2 ≤ Fintype.card (Named R)) (nz : Fintype.card (Subtype (N C)) = 3)
    (zz : Fintype.card (Subtype (Z C)) = 2) : Ciso C C A B := by
  have back : ¬Apart C B := by
    obtain ⟨i⟩ : Nonempty (Named R) := Fintype.card_pos_iff.mp (by omega)
    exact fun u => mix (apart_transfer g' u e' m (fun F hf => (h F hf).symm) i)
  obtain ⟨v,x,y,t⟩ := Triad.frame g e mix nm nz
  obtain ⟨v',x',t',j,u,p,_⟩ := Triad.aligned t g g' e e' h
  obtain ⟨_,_,a⟩ := Triad.attach t g e mix zz
  obtain ⟨_,_,b⟩ := Triad.attach t' g' e' back zz
  obtain ⟨q,r⟩ := a.read b g g' m h lo
  exact a.iso b g g' j u p q r

end LC.Split

/-! ## PMStable -/
namespace LC.Split
open ZM
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
  {C : W → Col V} {A B : Graph W} {R : V → Bool} {z : V → Col V}

/-- In the non-separated case stability forces at least two nonzero
vertices and at least one zero. This is the entire size argument. -/
theorem crossed (g : Simple A) (g' : Simple B) (k : Fintype.card W ≤ 5)
    (m : ∀ i : Named R, z i i = false) (support : ∀ x i, C x i = true → R i = true)
    (lo : 2 ≤ Fintype.card (Named R)) (h : Equal R C z A B)
    (e : Stable C A) (e' : Stable C B) (mix : ¬Apart C A) : Ciso C C A B := by
  obtain ⟨i⟩ : Nonempty (Named R) := Fintype.card_pos_iff.mp (by omega)
  have back : ¬Apart C B :=
    fun u => mix (apart_transfer g' u e' m (fun F hf => (h F hf).symm) i)
  obtain ⟨a,b⟩ := scarce g e mix
  have sum : Fintype.card (Subtype (Z C)) + Fintype.card (Subtype (N C)) ≤ 5 := by
    have q := Fintype.card_congr (Equiv.sumCompl (Z C))
    rw [Fintype.card_sum] at q
    exact q.le.trans k
  by_cases one : Fintype.card (Subtype (Z C)) = 1
  · exact Anchor.single_step g g' e e' mix back m h lo one k
  by_cases pair : Fintype.card (Subtype (N C)) = 2
  · have v : PairCross C A := ⟨g,e,pair,mix⟩
    exact v.recover ⟨g',e',pair,back⟩ m h support
  have two : Fintype.card (Subtype (Z C)) = 2 := by omega
  have three : Fintype.card (Subtype (N C)) = 3 := by omega
  by_cases mono : ∀ i j, N C i → N C j → C i = C j
  · exact three_two_same g g' e e' mono m h lo three two
  exact three_two_mixed g g' e e' mix mono m h lo three two

theorem stable_of_independent
    (step : ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq W], IndependentStep V W) :
    StableStep := by
  intro W V _ _ _ _ A B C R z g h k m support lo d e e'
  by_cases a : Apart C A
  · exact detached_step g h a e e' m d lo k (step _ _)
  exact crossed g h k m support lo d e e' a

end LC.Split

/-! ## LMGridRows -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure
variable [Fintype W] [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

omit [DecidableEq W] in
theorem Grid.nb_b (h : Grid C a b c d e) (g : Rect A b c d e) (w : Col V) [DecidableEq (Col V)] :
    nb C A b w =
      (if C a = w then (A a b).toNat else 0) + (if C d = w then fl A b d e else 0) := by
  classical
  by_cases m : C d = w <;>
    simp [nb,h.toFive.sum,g.diag,g.bc0,g.symm b a,←h.col,m,fl,add_assoc]

omit [DecidableEq W] in
theorem Grid.nb_a (h : Grid C a b c d e) (g : Rect A b c d e) (w : Col V) [DecidableEq (Col V)] :
    nb C A a w =
      (if C b = w then fl A a b c else 0) + (if C d = w then fl A a d e else 0) := by
  classical
  by_cases m : C d = w <;> by_cases n : C b = w <;>
    simp [nb,h.toFive.sum,g.diag,←h.col,←h.row,m,n,fl,add_assoc]

namespace Balanced
variable (l : Balanced C A B a b c d e)
include l

theorem change_flags (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (ab : A a b = false) (bb : B a b = true) :
    A a c = true ∧ B a c = false ∧ fl A b d e = fl B c d e ∧ fl A c d e = fl B b d e := by
  have h := l.shape
  have S := l.rsum
  unfold fl at S
  rw [ab,bb] at S
  have u := bit_le (A a c)
  have v := bit_le (B a c)
  have ac : A a c = true := by
    cases k : A a c
    · rw [k] at S; simp at S; omega
    rfl
  have bc : B a c = false := by
    cases k : B a c
    · rfl
    rw [k,ac] at S; simp at S
  have sb := h.side l.left.toSimple l.right.toSimple l.aligned
  obtain ⟨hb,hc⟩ := sb
  rw [ab,bb] at hb
  rw [ac,bc] at hc
  have hb' := fl_le B b d e
  have hc' := fl_le A c d e
  simp only [Bool.toNat_false,Bool.toNat_true] at hb hc
  refine ⟨ac,bc,?_⟩
  by_cases row : fl A b d e = 1
  · have u' := l.force_tie t ab bb row
    rw [ac] at u'
    simp only [Bool.toNat_true] at u'
    omega
  by_cases col : fl B c d e = 1
  · have t' : ∀ F, Obs F → Score R C Z B F = Score R C Z A F := fun F o => (t F o).symm
    have u' := l.symm.swap_rows.force_tie t' bc ac col
    rw [bb] at u'
    simp only [Bool.toNat_true] at u'
    omega
  omega

theorem swap_sums (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (ab : A a b = false) (bb : B a b = true)
    (F : Col V × (Col V → ℕ) → ℕ) :
    F (C b,nb C A b) + F (C c,nb C A c) =
    F (C b,nb C B b) + F (C c,nb C B c) := by
  classical
  obtain ⟨ac,bc,j,k⟩ := l.change_flags t ab bb
  have h := l.shape
  have r1 : nb C A b = nb C B c := by
    funext w
    rw [h.nb_b l.left,h.swap_rows.nb_b l.right.swap_rows,ab,bc,j]
  have r2 : nb C A c = nb C B b := by
    funext w
    rw [h.swap_rows.nb_b l.left.swap_rows,h.nb_b l.right,ac,bb,k]
  rw [r1,r2,h.row,Nat.add_comm]

theorem side_sums (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (F : Col V × (Col V → ℕ) → ℕ) :
    F (C b,nb C A b) + F (C c,nb C A c) =
    F (C b,nb C B b) + F (C c,nb C B c) := by
  classical
  by_cases eq : A a b = B a b
  · have h := l.shape
    have S := l.rsum
    unfold fl at S
    rw [eq] at S
    have z : A a c = B a c := by
      have s := Nat.add_left_cancel S
      generalize A a c = m, B a c = n at s ⊢
      cases m <;> cases n <;> simp at s ⊢
    obtain ⟨hb,hc⟩ := h.side l.left.toSimple l.right.toSimple l.aligned
    rw [eq] at hb
    rw [z] at hc
    have r1 : nb C A b = nb C B b := by
      funext w; rw [h.nb_b l.left,h.nb_b l.right,eq,Nat.add_right_cancel hb]
    have r2 : nb C A c = nb C B c := by
      funext w
      rw [h.swap_rows.nb_b l.left.swap_rows,h.swap_rows.nb_b l.right.swap_rows,z,Nat.add_right_cancel hc]
    rw [r1,r2]
  cases u : A a b <;> cases v : B a b <;> rw [u,v] at eq
  · contradiction
  · exact l.swap_sums t u v F
  · exact (l.symm.swap_sums (R:=R) (Z:=Z) (fun F o => (t F o).symm) v u F).symm
  contradiction

theorem profiles (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    ∃ p : Equiv.Perm W, (∀ x, C x = C (p x)) ∧
    ∀ x, nb C A x = nb C B (p x) := by
  classical
  let f := fun x => (C x,nb C A x)
  let g := fun x => (C x,nb C B x)
  have stat (F : Col V × (Col V → ℕ) → ℕ) : (∑ x, F (f x)) = ∑ x, F (g x) := by
    have h := l.shape
    have m : nb C A a = nb C B a := by
      funext w; rw [h.nb_a l.left,h.nb_a l.right,l.rsum,l.csum]
    have r := l.side_sums t F
    have s := l.rot.side_sums t F
    simp only [f,g,h.toFive.sum,m]
    omega
  obtain ⟨p,e⟩ := perm_stat f g stat
  exact ⟨p,fun x => congrArg Prod.fst (e x),fun x => congrArg Prod.snd (e x)⟩
end Balanced

omit [DecidableEq W] in
theorem pull_nb (p : Equiv.Perm W) (e : ∀ x, C x = C (p x)) (x : W) :
    nb C (pull p A) x = nb C A (p x) := by
  classical
  funext w
  unfold nb
  rw [←Equiv.sum_comp p (fun y => if C y = w then (A (p x) y).toNat else 0)]
  apply Finset.sum_congr rfl
  intro y _
  simp [pull,←e y]

theorem pull_ord (p : Equiv.Perm W) (A : Graph W) :
    ordinary (pull p A) = ordinary A := by
  unfold ordinary
  rw [←Equiv.sum_comp p (fun u => mass (lc A u))]
  apply Finset.sum_congr rfl
  intro u _
  unfold mass
  rw [←Equiv.sum_comp p (deg (lc A (p u)))]
  apply Finset.sum_congr rfl
  intro x _
  apply wt_eq p
  intro y
  simp [lc,pull,p.injective.eq_iff]

end LC.LM

/-! ## LMAllThree -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

variable [Fintype W] [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

omit [DecidableEq W] in
theorem nb_neigh (C : W → V → Bool) (A : Graph W) (u : W) :
    nb C A u = Split.neigh C A u := by
  classical
  funext v
  unfold nb Split.neigh
  apply Finset.sum_congr rfl
  intro y _
  cases A u y <;> simp

theorem matching (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (n : ∀ x, C x ≠ nullC)
    (m : Fintype.card W ≤ 5)
    (sum : ordinary A = ordinary B)
    (q : Equiv.Perm W) (col : ∀ x, C x = C (q x)) (f : ∀ x, nb C A x = nb C B (q x)) :
    Ciso C C A B := by
  have d (x) : Split.neigh C A x = Split.neigh C (pull q B) x := by
    rw [←nb_neigh,←nb_neigh,pull_nb q col,f]
  have ord : ordinary A = ordinary (pull q B) := by rw [pull_ord,sum]
  have h := Split.align_profile m g (pull_simple g' q) (C:=C) (fun x y _ => p x y)
    (fun x y _ => pull_proper p' q col x y) n d ord
  exact pull_fan h ⟨q,col,fun _ _ => rfl⟩

theorem Grid.complete (h : Grid C a b c d e) (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  obtain ⟨u,e,w⟩ := h.line.match_centers p p' h.nz t
  have row : AlignedRows C A (pull u B) := fun x => (w x).trans (pull_color C B u e x).symm
  have t' : ∀ F, Obs F → Score R C Z A F = Score R C Z (pull u B) F := by
    intro F o; rw [t F o,pull_score C B u e o]
  have k := pull_simple g' u
  have n := pull_proper p' u e
  have l := h.to_balanced g k p n row t'
  obtain ⟨q,col,f⟩ := l.profiles t'
  have j := matching g k p n h.nz h.toFive.small (l.ordinary_eq t') q col f
  exact pull_fan j ⟨u,e,fun _ _ => rfl⟩

def Alone (C : W → V → Bool) (a : W) := ∀ x, C x = C a → x = a

omit [Fintype V] in
theorem classify_three (m : Fintype.card W ≤ 5) (n : ∀ x, C x ≠ nullC)
    (l : addC (C a) (C b) = C c)
    (q : Three C (C a) (C b) (C c)) :
    (∃ x y z, Fan C x y (C z)) ∨ (∃ i j k u v, Grid C i j k u v) := by
  classical
  have fam (x y z : W) (e : addC (C x) (C y) = C z)
      (cover : Three C (C x) (C y) (C z)) (a1 : Alone C x) (a2 : Alone C y) :
      Fan C x y (C z) := by
    have xy : x ≠ y := by intro i; subst y; rw [add_self] at e; exact n _ e.symm
    refine ⟨xy,e,?_,n,a1,a2⟩
    intro w wx wy
    rcases cover w with t|t|t
    · exact (wx (a1 w t)).elim
    · exact (wy (a2 w t)).elim
    exact t
  have grid (x y z : W) (e : addC (C x) (C y) = C z) (u : ¬Alone C x) (v : ¬Alone C y) :
      ∃ p q, Grid C z x p y q := by
    unfold Alone at u v
    push_neg at u v
    obtain ⟨p,hp,np⟩ := u
    obtain ⟨q,hq,nq⟩ := v
    have xy : C x ≠ C y := by intro i; rw [i,add_self] at e; exact n _ e.symm
    have xz : C x ≠ C z := by intro i; exact n y (inj _ (e.trans (i.symm.trans (zz _).symm)))
    have yz : C y ≠ C z := by
      intro i; rw [comm] at e; exact n x (inj _ (e.trans (i.symm.trans (zz _).symm)))
    have five : Five z x p y q := by
      apply Five.from_card m
      · exact fun i => xz (congrArg C i).symm
      · exact fun i => xz (hp.symm.trans (congrArg C i).symm)
      · exact fun i => yz (congrArg C i).symm
      · exact fun i => yz (hq.symm.trans (congrArg C i).symm)
      · exact Ne.symm np
      · exact fun i => xy (congrArg C i)
      · exact fun i => xy ((congrArg C i).trans hq)
      · exact fun i => xy (hp.symm.trans (congrArg C i))
      · exact fun i => xy (hp.symm.trans ((congrArg C i).trans hq))
      exact Ne.symm nq
    exact ⟨p,q,five,xz.symm,yz.symm,xy,hp.symm,hq.symm,e,n⟩
  have bc : addC (C b) (C c) = C a := by rw [←l,cancel']
  have ca : addC (C c) (C a) = C b := by rw [comm,←l,cancel]
  have q1 : Three C (C b) (C c) (C a) := by intro x; have := q x; tauto
  have q2 : Three C (C c) (C a) (C b) := by intro x; have := q x; tauto
  by_cases i : Alone C a
  · by_cases j : Alone C b
    · exact .inl ⟨_,_,_,fam a b c l q i j⟩
    by_cases k : Alone C c
    · exact .inl ⟨_,_,_,fam c a b ca q2 k i⟩
    obtain ⟨p,r,h⟩ := grid b c a bc j k
    exact .inr ⟨_,_,_,_,_,h⟩
  by_cases j : Alone C b
  · by_cases k : Alone C c
    · exact .inl ⟨_,_,_,fam b c a bc q1 j k⟩
    obtain ⟨p,r,h⟩ := grid c a b ca k i
    exact .inr ⟨_,_,_,_,_,h⟩
  obtain ⟨p,r,h⟩ := grid a b c l i j
  exact .inr ⟨_,_,_,_,_,h⟩

theorem three_complete (m : Fintype.card W ≤ 5) (n : ∀ x, C x ≠ nullC)
    (l : addC (C a) (C b) = C c) (q : Three C (C a) (C b) (C c))
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  rcases classify_three m n l q with ⟨_,_,_,f⟩ | ⟨_,_,_,_,_,h⟩
  · exact f.complete g g' p p' m t
  exact h.complete g g' p p' t

end LC.LM

/-! ## LMQuad -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

structure Quad (C : W → V → Bool) (a b c d : W) : Prop where
  sum : addC (C a) (C b) = C c
  ab : C a ≠ C b
  ac : C a ≠ C c
  bc : C b ≠ C c
  da : C d ≠ C a
  db : C d ≠ C b
  dc : C d ≠ C c
  nz : ∀ i, C i ≠ nullC
  cover : ∀ x, C x = C a ∨ C x = C b ∨ C x = C c ∨ C x = C d

theorem Quad.rot (h : Quad C a b c d) : Quad C b c a d := by
  refine ⟨?_,h.bc,h.ab.symm,h.ac.symm,h.db,h.dc,h.da,h.nz,?_⟩
  · rw [←h.sum,cancel']
  intro x; have := h.cover x; tauto

theorem Quad.inner (h : Quad C a b c d) (q : C x ≠ C d) :
    C x = C a ∨ C x = C b ∨ C x = C c := by have := h.cover x; tauto

theorem Quad.add (h : Quad C a b c d) (x0 : C x ≠ C d) (y0 : C y ≠ C d)
    (xy : C x ≠ C y) :
    (addC (C x) (C y) = C a ∨ addC (C x) (C y) = C b ∨ addC (C x) (C y) = C c) ∧
    (∀ u, C u ≠ C d → C u ≠ C x → C u ≠ C y → addC (C x) (C y) = C u) := by
  have main (i j k : W) (q : Quad C i j k d) (xx : C x = C i) (yy : C y = C j) :
      addC (C x) (C y) = C k ∧
      (∀ u, C u ≠ C d → C u ≠ C x → C u ≠ C y → addC (C x) (C y) = C u) := by
    rw [xx,yy,q.sum]
    refine ⟨rfl,?_⟩
    intro u uu ui uj
    exact ((q.inner uu).resolve_left ui |>.resolve_left uj).symm
  have inv (i j k : W) (q : Quad C i j k d) (xx : C x = C j) (yy : C y = C i) :
      addC (C x) (C y) = C k ∧
      (∀ u, C u ≠ C d → C u ≠ C x → C u ≠ C y → addC (C x) (C y) = C u) := by
    rw [xx,yy,comm,q.sum]
    refine ⟨rfl,?_⟩
    intro u uu uj ui
    exact ((q.inner uu).resolve_left ui |>.resolve_left uj).symm
  rcases h.inner x0 with i|i|i <;> rcases h.inner y0 with j|j|j
  · exact (xy (i.trans j.symm)).elim
  · have f := main _ _ _ h i j; tauto
  · have f := inv _ _ _ h.rot.rot i j; tauto
  · have f := inv _ _ _ h i j; tauto
  · exact (xy (i.trans j.symm)).elim
  · have f := main _ _ _ h.rot i j; tauto
  · have f := main _ _ _ h.rot.rot i j; tauto
  · have f := inv _ _ _ h.rot i j; tauto
  exact (xy (i.trans j.symm)).elim

theorem Quad.missing (h : Quad C a b c d) (x0 : C x ≠ C d) (u : W) :
    addC (C d) (C x) ≠ C u := by
  intro eq
  have p : C u ≠ C d := fun j => h.nz _ (inj _ (eq.trans (j.trans (zz _).symm)))
  have q : C u ≠ C x := by
    intro j; rw [comm] at eq; exact h.nz _ (inj _ (eq.trans (j.trans (zz _).symm)))
  have r := (h.add p x0 q).1
  rw [←eq,comm (C d),comm _ (C x),cancel] at r
  exact r.elim h.da (fun t => t.elim h.db h.dc)

theorem Quad.no_four (h : Quad C a b c d) (i j u v : W)
    (ij : C i ≠ C j) (iu : C i ≠ C u) (iv : C i ≠ C v)
    (ju : C j ≠ C u) (jv : C j ≠ C v) (uv : C u ≠ C v) :
    addC (C i) (C j) ≠ addC (C u) (C v) := by
  have no (x y z w : W) (xi : C x = C d) (xy : C x ≠ C y) (xz : C x ≠ C z)
      (xw : C x ≠ C w) (zw : C z ≠ C w) : addC (C x) (C y) ≠ addC (C z) (C w) := by
    rw [xi] at xy xz xw ⊢
    rcases (h.add xz.symm xw.symm zw).1 with t|t|t <;> rw [t] <;> exact h.missing xy.symm _
  by_cases hi : C i = C d
  · exact no i j u v hi ij iu iv uv
  by_cases hj : C j = C d
  · rw [comm]; exact no j i u v hj ij.symm ju jv uv
  by_cases hu : C u = C d
  · exact (no u v i j hu uv iu.symm ju.symm ij).symm
  by_cases hv : C v = C d
  · rw [comm (C u)]; exact (no v u i j hv uv.symm iv.symm jv.symm ij).symm
  have r := (h.add hi hj ij).2
  exact (uv ((r _ hu iu.symm ju.symm).symm.trans (r _ hv iv.symm jv.symm))).elim

variable [Fintype W] [Fintype V]

theorem negative_has {D : W → V → Bool} {t : V → Bool} (lo : delta C D t < 0) :
    ∃ x, C x = t := by
  classical
  by_contra bad
  have h : freq C t = 0 := by simp [freq,not_exists.mp bad]
  have non := cnt_nonneg D t
  unfold delta cnt at lo
  omega

theorem Quad.rigid (q : Quad C a b c d) (p : Proper C A) (p' : Proper C B)
    (n : ∀ x, C x ≠ nullC)
    (eq : freq (pivotColors C A x) = freq (pivotColors C B y))
    (ne : C x ≠ C y) : freq (pivotColors C A x) = freq C := by
  let D := pivotColors C A x
  have sy (t : V → Bool) : delta C D (addC (C y) t) = -delta C D t := by
    simpa only [delta,cnt,←eq,D] using ZM.shift C B y t
  have sx (t : V → Bool) : delta C D (addC (C x) t) = -delta C D t := ZM.shift C A x t
  have dx : delta C D (C x) = 0 := by simp [delta,cnt,D,center_fixed p n x]
  have dy : delta C D (C y) = 0 := by simp only [delta,cnt,D,eq,center_fixed p' n y,sub_self]
  have non (u : V → Bool) : 0 ≤ delta C D u := by
    by_contra bad
    have lo := lt_of_not_ge bad
    have lo' : delta C D (addC (C y) (addC (C x) u)) < 0 := by rw [sy,sx,neg_neg]; exact lo
    obtain ⟨i,ih⟩ := negative_has lo
    obtain ⟨j,jh⟩ := negative_has lo'
    rw [←ih] at jh lo
    rw [←ih,←jh] at lo'
    have avoid (v : W) (vv : delta C D (C v) < 0) : C v ≠ C x ∧ C v ≠ C y := by
      constructor
      · intro h; rw [h,dx] at vv; omega
      intro h; rw [h,dy] at vv; omega
    have e : addC (C x) (C i) = addC (C y) (C j) := by rw [jh,cancel]
    have ij : C i ≠ C j := by
      intro m; rw [←m,comm (C x),comm (C y)] at e; exact ne (inj _ e)
    obtain ⟨ix,iy⟩ := avoid i lo
    obtain ⟨jx,jy⟩ := avoid j lo'
    exact q.no_four x i y j ix.symm ne jx.symm iy ij jy.symm e
  funext u
  have h := non (addC (C x) u)
  rw [sx] at h
  have w := non u
  unfold delta cnt D at h w
  omega

variable [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}
theorem Quad.match_centers (q : Quad C a b c d) (p : Proper C A) (p' : Proper C B)
    (n : ∀ x, C x ≠ nullC)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    ∃ f : Equiv.Perm W, (∀ x, C x = C (f x)) ∧
      ∀ x, freq (pivotColors C A x) = freq (pivotColors C B (f x)) := by
  obtain ⟨u,m⟩ := match_frequencies t
  let a := fun x => (C x, freq (pivotColors C A x))
  let b := fun x => (C x, freq (pivotColors C B x))
  have stat (F : (Col V × (Col V → ℕ)) → ℕ) : (∑ x, F (a x)) = ∑ x, F (b x) := by
    let base := fun x => F (C x, freq C)
    have diff (x : W) : F (a x) + base (u x) = F (b (u x)) + base x := by
      by_cases h : C x = C (u x)
      · simp [a,b,base,m x,h]
      have r := q.rigid p p' n (m x) h
      simp only [a,b,base,←m x,r,Nat.add_comm]
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => diff x)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp u base,
      Equiv.sum_comp u (fun x => F (b x))] at s
    exact Nat.add_right_cancel s
  obtain ⟨f,e⟩ := perm_stat a b stat
  exact ⟨f,fun x => congrArg Prod.fst (e x),fun x => congrArg Prod.snd (e x)⟩


end LC.LM

/-! ## LMQuadOuter -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

variable [Fintype W] [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}
variable {s : W → Bool}

omit [DecidableEq W] in
theorem nb_missing (T : Graph W) (x : W) (h : ∀ y, α ≠ C y) : nb C T x α = 0 := by
  classical
  have k (y : W) := (h y).symm
  simp [nb,k]

omit [DecidableEq W] in
theorem Quad.outer_fixed (h : Quad C a b c d) (m : AlignedRows C A B)
    (p : Proper C A) (p' : Proper C B)
    (x : W) (xd : C x = C d)
    (y : W) (only : Alone C y) : A x y = B x y := by
  by_cases eq : C y = C d
  · rw [p x y (xd.trans eq.symm),p' x y (xd.trans eq.symm)]
  have t := m.balance x (C y)
  rw [xd,nb_missing A x (h.missing eq),nb_missing B x (h.missing eq),
    nb_single only,nb_single only] at t
  generalize A x y = i, B x y = j at *
  cases i <;> cases j <;> simp at t ⊢

omit [DecidableEq W] in
theorem Quad.inner_fixed (h : Quad C a b c d) (m : AlignedRows C A B)
    (p : Proper C A) (p' : Proper C B)
    (only : Alone C d) (x : W) : A x d = B x d := by
  by_cases eq : C x = C d
  · rw [p _ _ eq,p' _ _ eq]
  have t := m.balance x (C d)
  rw [comm (C x),nb_missing A x (h.missing eq),nb_missing B x (h.missing eq),
    nb_single only,nb_single only] at t
  generalize A x d = i, B x d = j at *
  cases i <;> cases j <;> simp at t ⊢

theorem Circuit.sync (q : Circuit C s a b c) (xy : C a ≠ C b) (xz : C a ≠ C c) (yz : C b ≠ C c)
    (other : ∀ x y, s x = false ∨ s y = false → A x y = B x y) (g : Simple A) (g' : Simple B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    SameLine A B a b c ∨ Mono3 A a b c false ∧ Mono3 B a b c true ∨
      Mono3 A a b c true ∧ Mono3 B a b c false := by
  let T := fun (j : (V → Bool) → ℕ) (x y : W) => flow j A C x y + lost j B C x y
  let U := fun (j : (V → Bool) → ℕ) (x y : W) => flow j B C x y + lost j A C x y
  have p (j : (V → Bool) → ℕ) (x y : W) (e : s x = false ∨ s y = false) :
      T j x y = U j x y := by simp [T,U,flow,lost,other x y e]
  have k (j : (V → Bool) → ℕ) := cut_square s (T j) (U j) (p j)
    (by simpa only [T,U,Finset.sum_add_distrib] using weighted t j)
  simp only [q.sum3,T,U,flow,lost,g.diag,g'.diag,Bool.toNat_false,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    g.symm b a,g'.symm b a,g.symm c a,g'.symm c a,g.symm c b,g'.symm c b,
    add_comm (C b) (C a),add_comm (C c) (C b),add_comm (C a) (C c),q.sum,q.rot.sum,q.rot.rot.sum] at k
  have kb := k (probe (C b))
  have kc := k (probe (C c))
  simp only [probe_same,probe_ne (xy),probe_ne (xz),
    probe_ne (yz),probe_ne (yz.symm),Nat.mul_zero,Nat.mul_one,
    Nat.zero_add,Nat.add_zero] at kb kc
  apply Edge_class <;> omega


theorem Circuit.done (q : Circuit C s a b c) (xy : C a ≠ C b) (xz : C a ≠ C c) (yz : C b ≠ C c)
    (other : ∀ x y, s x = false ∨ s y = false → A x y = B x y)
    (g : Simple A) (g' : Simple B)
    (p : Proper C A) (p' : Proper C B) (n : ∀ x, C x ≠ nullC) (m : Fintype.card W ≤ 5)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : A = B := by
  rcases q.sync xy xz yz other g g' t with f|⟨l,r⟩|⟨l,r⟩
  · exact q.eq g g' f other
  · exact (triangle_impossible m (q.fill g g' l r other) q n p t).elim
  exact (triangle_impossible m (q.fill g' g r l (fun x y e => (other x y e).symm))
    q n p' (R:=R) (Z:=Z) (fun F o => (t F o).symm)).elim

theorem Quad.outer (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C d)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : A = B := by
  have ma : Alone C a := by
    intro x w
    rcases f.all x with j|j|j|j|j <;> subst x <;>
      simp [ce,h.ab.symm,h.ac.symm,h.da] at w ⊢
  have mb : Alone C b := by
    intro x w
    rcases f.all x with j|j|j|j|j <;> subst x <;>
      simp [ce,h.ab,h.bc.symm,h.db] at w ⊢
  have mc : Alone C c := by
    intro x w
    rcases f.all x with j|j|j|j|j <;> subst x <;>
      simp [ce,h.ac,h.bc,h.dc] at w ⊢
  have eq (x : W) (sx : support3 a b c x = false) (y : W) : A x y = B x y := by
    have xd : C x = C d := by
      rcases f.all x with j|j|j|j|j <;> subst x <;> simp [support3,ce] at sx ⊢
    rcases f.all y with j|j|j|j|j <;> subst y
    · exact h.outer_fixed m p p' x xd a ma
    · exact h.outer_fixed m p p' x xd b mb
    · exact h.outer_fixed m p p' x xd c mc
    · rw [p _ _ xd,p' _ _ xd]
    rw [p _ _ (xd.trans ce.symm),p' _ _ (xd.trans ce.symm)]
  have q : Circuit C (support3 a b c) a b c :=
    ⟨f.ab,f.ac,f.bc,by simp [support3],h.sum⟩
  apply q.done h.ab h.ac h.bc _ g g' p p' h.nz f.small t
  intro x y w
  rcases w with v|v
  · exact eq x v y
  rw [g.symm,g'.symm,eq y v x]
end LC.LM

/-! ## LMTrade -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}

open LC.Pure
variable [Fintype W] [DecidableEq W]
structure Trade (A B : Graph W) (a b c d e : W) : Prop where
  ag : Simple A
  bg : Simple B
  aa : A a e = false
  bb : B a e = false
  xy : A a b = false
  xz : A a c = false
  yx : B a b = true
  zx : B a c = true
  ey : A b e = true
  ez : A c e = true
  ye : B b e = false
  ze : B c e = false
  ad : A a d = B a d
  bd : A b d = B b d
  cd : A c d = B c d
  de : A d e = B d e
  bc : A b c = B b c

omit [DecidableEq W] in
theorem Five.sumZ (h : Five a b c d e) (f : W → ℤ) :
    (∑ x, f x) = f a + f b + f c + f d + f e := by
  classical
  have all : (Finset.univ : Finset W) = {a,b,c,d,e} := by
    ext x
    simp [h.all x]
  rw [all]
  simp [h.ab,h.ac,h.ad,h.ae,h.bc,h.bd,h.be,h.cd,h.ce,h.de]
  omega

theorem ord_count (A : Graph W) :
    (ordinary A : ℤ) = (∑ x, ∑ y, ∑ z, count (lc A x y z)) := by
  simp only [ordinary,deg,mass,wt,count,Nat.cast_sum]

namespace Trade
variable (w : Trade A B a b c d e)
include w
set_option maxHeartbeats 4000000 in
theorem ord_diff (h : Five a b c d e) :
    (ordinary B : ℤ) - ordinary A =
      (count (A a d) - count (A d e)) * (4 - 12 * (count (A b d) + count (A c d))) := by
  have g := w.ag
  have g' := w.bg
  simp only [ord_count,h.sumZ,lc,g.diag,g'.diag,
    g.symm b a,g'.symm b a,
    g.symm c a,g'.symm c a,
    g.symm d a,g'.symm d a,
    g.symm e a,g'.symm e a,
    g.symm c b,g'.symm c b,
    g.symm d b,g'.symm d b,
    g.symm e b,g'.symm e b,
    g.symm d c,g'.symm d c,
    g.symm e c,g'.symm e c,
    g.symm e d,g'.symm e d,
    w.aa,w.bb,w.xy,w.xz,w.yx,w.zx,w.ey,w.ez,w.ye,w.ze,
    ←w.ad,←w.bd,←w.cd,←w.de,←w.bc,
    h.ab,h.ab.symm,h.ac,h.ac.symm,h.ad,h.ad.symm,h.ae,h.ae.symm,h.bc,h.bc.symm,h.bd,h.bd.symm,h.be,h.be.symm,h.cd,h.cd.symm,h.ce,h.ce.symm,h.de,h.de.symm,
    ne_eq,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
    Bool.false_and,Bool.true_and,Bool.and_true,Bool.and_false,Bool.false_xor,Bool.true_xor,
    Bool.xor_false,Bool.xor_true, Bool.not_false,Bool.not_true]
  simp only [count_and,count_xor,count_not,show count false = 0 by rfl,show count true = 1 by rfl,
    zero_mul,zero_add,add_zero,one_mul]
  ring

omit [DecidableEq W] in
theorem volume (h : Five a b c d e) : mass A = mass B := by
  have g := w.ag
  have g' := w.bg
  simp only [mass,deg,wt,h.sum,g.diag,g'.diag,
    g.symm b a,g'.symm b a,
    g.symm c a,g'.symm c a,
    g.symm d a,g'.symm d a,
    g.symm e a,g'.symm e a,
    g.symm c b,g'.symm c b,
    g.symm d b,g'.symm d b,
    g.symm e b,g'.symm e b,
    g.symm d c,g'.symm d c,
    g.symm e c,g'.symm e c,
    g.symm e d,g'.symm e d,
    w.aa,w.bb,w.xy,w.xz,w.yx,w.zx,w.ey,w.ez,w.ye,w.ze,
    ←w.ad,←w.bd,←w.cd,←w.de,←w.bc,
    Bool.toNat_false,Bool.toNat_true,add_zero,zero_add]
  omega

omit [DecidableEq W] in
theorem inside_eq (h : Five a b c d e) (p : W → Bool) (m : p e = p a) :
    inside A p = inside B p := by
  have g := w.ag
  have g' := w.bg
  simp only [inside,h.sum,g.diag,g'.diag,
    g.symm b a,g'.symm b a,
    g.symm c a,g'.symm c a,
    g.symm d a,g'.symm d a,
    g.symm e a,g'.symm e a,
    g.symm c b,g'.symm c b,
    g.symm d b,g'.symm d b,
    g.symm e b,g'.symm e b,
    g.symm d c,g'.symm d c,
    g.symm e c,g'.symm e c,
    g.symm e d,g'.symm e d,
    w.aa,w.bb,w.xy,w.xz,w.yx,w.zx,w.ey,w.ez,w.ye,w.ze,
    ←w.ad,←w.bd,←w.cd,←w.de,←w.bc,m,bit_mul,
    Bool.toNat_false,Bool.toNat_true,add_zero,zero_add,zero_mul,one_mul]
  ring

theorem fixed_eq (h : Five a b c d e) (p : W → Bool) (m : p e = p a) :
    mass (flip A p) = mass (flip B p) := by
  have eq := flip_count w.ag p
  rw [w.inside_eq h p m,w.volume h] at eq
  exact Nat.add_right_cancel (eq.trans (flip_count w.bg p).symm)

theorem ends [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Five a b c d e) (m : C e = C a)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) :
    A a d = A d e := by
  have eq := score_mass t
  have fixed (i : Named R) := w.fixed_eq h (fun x => C x i) (congrFun m i)
  simp only [fixed] at eq
  have y := w.ord_diff h
  rw [Nat.add_left_cancel eq,sub_self] at y
  have pos : 4 - 12 * (count (A b d) + count (A c d)) ≠ 0 := by omega
  have z := (mul_eq_zero.mp y.symm).resolve_right pos
  unfold count at z
  generalize A a d = x,A d e = u at z ⊢
  cases x <;> cases u <;> simp at z ⊢

theorem iso [Fintype V] {R : V → Bool} {Z : V → V → Bool}
    (h : Five a b c d e) (m : C e = C a)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  have same := w.ends h m t
  let u := Equiv.swap a e
  have ha : u a = e := Equiv.swap_apply_left _ _
  have he : u e = a := Equiv.swap_apply_right _ _
  have hb : u b = b := Equiv.swap_apply_of_ne_of_ne h.ab.symm h.be
  have hc : u c = c := Equiv.swap_apply_of_ne_of_ne h.ac.symm h.ce
  have hd : u d = d := Equiv.swap_apply_of_ne_of_ne h.ad.symm h.de
  have g' := w.bg
  refine ⟨u,?_,?_⟩
  · intro x
    rcases h.all x with j|j|j|j|j <;> subst x <;> simp [ha,hb,hc,hd,he,m]
  suffices A = pull u B by
    intro x y; rw [this]; rfl
  apply h.unique w.ag (pull_simple g' u)
  all_goals
    simp only [SameLine,SameCross,pull,ha,hb,hc,hd,he,
      g'.symm b a,g'.symm c a,g'.symm d a,g'.symm e a,g'.symm c b,g'.symm d b,g'.symm e b,g'.symm d c,g'.symm e c,g'.symm e d,
      w.aa,w.bb,w.xy,w.xz,w.yx,w.zx,w.ey,w.ez,w.ye,w.ze,
      ←w.ad,←w.bd,←w.cd,←w.de,←w.bc,same,and_self]

end Trade
end LC.LM

/-! ## LMQuadInner -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}


theorem Five.flipFirst (f : Five a b c d e) : Five e b c d a :=
  ⟨f.be.symm,f.ce.symm,f.de.symm,f.ae.symm,f.bc,f.bd,f.ab.symm,f.cd,f.ac.symm,f.ad.symm,
    fun x => by have := f.all x; tauto⟩

theorem Quad.replaceFirst (h : Quad C a b c d) (ce : C e = C a) : Quad C e b c d := by
  refine ⟨?_,?_,?_,h.bc,?_,h.db,h.dc,h.nz,?_⟩ <;> rw [ce]
  · exact h.sum
  · exact h.ab
  · exact h.ac
  · exact h.da
  exact h.cover

theorem Quad.singles (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C a) :
    Alone C b ∧ Alone C c ∧ Alone C d := by
  refine ⟨?_,?_,?_⟩
  · intro x w
    rcases f.all x with j|j|j|j|j <;> subst x <;> simp [ce,h.ab,h.bc.symm,h.db] at w ⊢
  · intro x w
    rcases f.all x with j|j|j|j|j <;> subst x <;> simp [ce,h.ac,h.bc,h.dc] at w ⊢
  intro x w
  rcases f.all x with j|j|j|j|j <;> subst x <;> simp [ce,h.da.symm,h.db.symm,h.dc.symm] at w ⊢

theorem bool_change {s t : Bool} (h : s ≠ t) :
    s = false ∧ t = true ∨ s = true ∧ t = false := by
  cases s <;> cases t <;> simp at h ⊢

theorem iso_of_eq (C : W → V → Bool) (e : A = B) : Ciso C C A B := by
  subst B
  exact ⟨Equiv.refl W,fun _ => rfl,fun _ _ => rfl⟩

theorem iso_inverse (i : Ciso C C A B) : Ciso C C B A := by
  obtain ⟨q,l,u⟩ := i
  refine ⟨q.symm,?_,?_⟩
  · intro x; simpa using (l (q.symm x)).symm
  intro x y; simpa using (u (q.symm x) (q.symm y)).symm

variable [Fintype W] [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

omit [DecidableEq W] in
theorem Quad.pair (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C a)
    (m : AlignedRows C A B) (x : W) (xx : C x = C a) :
    (A x b).toNat + (B x c).toNat = (B x b).toNat + (A x c).toNat := by
  obtain ⟨mb,mc,_⟩ := h.singles f ce
  simpa only [xx,h.sum,nb_single mb,nb_single mc] using m.balance x (C b)

theorem Quad.once (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C a)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F)
    (ab : A a b = B a b) : A = B := by
  have ac := pair_same (h.pair f ce m a rfl) ab
  have deq := h.inner_fixed m p p' (h.singles f ce).2.2
  have row (y : W) : A a y = B a y := by
    rcases f.all y with j|j|j|j|j <;> subst y <;>
      simp [g.diag,g'.diag,ab,ac,deq,p _ _ ce.symm,p' _ _ ce.symm]
  have out (x : W) (r : support3 e b c x = false) (y : W) : A x y = B x y := by
    rcases f.all x with j|j|j|j|j <;> subst x
    · exact row y
    · simp [support3] at r
    · simp [support3] at r
    · rw [g.symm,g'.symm,deq]
    simp [support3] at r
  have q : Circuit C (support3 e b c) e b c :=
    ⟨f.be.symm,f.ce.symm,f.bc,by simp [support3],by rw [ce,h.sum]⟩
  have k := h.replaceFirst ce
  apply q.done k.ab k.ac k.bc _ g g' p p' h.nz f.small t
  intro x y w
  rcases w with v|v
  · exact out x v y
  rw [g.symm,g'.symm,out y v x]

omit [DecidableEq W] in
theorem Quad.trade (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C a)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (u : A a b = false) (v : B a b = true) (ne : A e b ≠ B e b) : Trade A B a b c d e := by
  classical
  obtain ⟨_,mc,md⟩ := h.singles f ce
  have deq := h.inner_fixed m p p' md
  have row (T : Graph W) : nb C T b (C a) = (T b a).toNat + (T b e).toNat := by
    simp [nb,f.sum,ce,h.ab.symm,h.ac.symm,h.da]
  have k := m.balance b (C a)
  rw [comm (C b),h.sum,nb_single mc,nb_single mc,row,row,g.symm b a,g'.symm b a,
      g.symm b e,g'.symm b e,u,v] at k
  simp only [Bool.toNat_true,Bool.toNat_false] at k
  have flip : A e b = true ∧ B e b = false := by
    rcases bool_change ne with ⟨r,s⟩ | r
    · simp only [r,s,Bool.toNat_false,Bool.toNat_true] at k
      have := bit_le (B b c)
      omega
    exact r
  obtain ⟨i,j⟩ := flip
  have bc : A b c = B b c := by
    simp only [i,j,Bool.toNat_false,Bool.toNat_true] at k
    have eq : (A b c).toNat = (B b c).toNat := by omega
    generalize A b c = x, B b c = y at eq ⊢
    cases x <;> cases y <;> simp at eq ⊢
  obtain ⟨ac,ac'⟩ := pair_up (h.pair f ce m a rfl) u v
  obtain ⟨ec',ec⟩ := pair_up (h.pair f ce m e ce).symm j i
  exact ⟨g,g',p _ _ ce.symm,p' _ _ ce.symm,u,ac,v,ac',
    (g.symm _ _).trans i,(g.symm _ _).trans ec,
    (g'.symm _ _).trans j,(g'.symm _ _).trans ec',
    deq a,deq b,deq c,by rw [g.symm,g'.symm,deq],bc⟩

theorem Quad.inner_complete (h : Quad C a b c d) (f : Five a b c d e) (ce : C e = C a)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  by_cases ab : A a b = B a b
  · exact iso_of_eq C (h.once f ce g g' p p' m t ab)
  by_cases eb : A e b = B e b
  · exact iso_of_eq C ((h.replaceFirst ce).once f.flipFirst ce.symm g g' p p' m t eb)
  rcases bool_change ab with ⟨i,j⟩|⟨i,j⟩
  · exact (h.trade f ce g g' p p' m i j eb).iso f ce t
  have w := h.trade f ce g' g p' p (fun x => (m x).symm) j i (Ne.symm eb)
  exact iso_inverse (w.iso (R:=R) (Z:=Z) f ce (fun F o => (t F o).symm))

end LC.LM

/-! ## LMWithLine -/
namespace LC.LM
open ZM
variable {V W : Type} {C : W → V → Bool} {A B : Graph W}
  {a b c d e x y : W} {α β γ : V → Bool}


theorem Five.cycle (f : Five a b c d e) : Five b c a d e :=
  ⟨f.bc,f.ab.symm,f.bd,f.be,f.ac.symm,f.cd,f.ce,f.ad,f.ae,f.de,
    fun x => by have := f.all x; tauto⟩

theorem Quad.excess (h : Quad C a b c d) (rep : ¬Function.Injective C) :
    ∃ e, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
  classical
  by_contra bad
  have cover (x : W) : x = a ∨ x = b ∨ x = c ∨ x = d := by
    by_contra u
    simp only [not_or] at u
    exact bad ⟨x,Ne.symm u.1,Ne.symm u.2.1,Ne.symm u.2.2.1,Ne.symm u.2.2.2⟩
  apply rep
  intro x y v
  rcases cover x with i|i|i|i <;> subst x <;> rcases cover y with j|j|j|j <;> subst y <;>
    simp [h.ab,h.ab.symm,h.ac,h.ac.symm,h.bc,h.bc.symm,h.da,h.da.symm,
      h.db,h.db.symm,h.dc,h.dc.symm] at v ⊢

variable [Fintype W] [Fintype V] [DecidableEq W] {R : V → Bool} {Z : V → V → Bool}

theorem Quad.aligned (h : Quad C a b c d) (f : Five a b c d e)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B) (m : AlignedRows C A B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  rcases h.cover e with j|j|j|j
  · exact h.inner_complete f j g g' p p' m t
  · exact h.rot.inner_complete f.cycle j g g' p p' m t
  · exact h.rot.rot.inner_complete f.cycle.cycle j g g' p p' m t
  exact iso_of_eq C (h.outer f j g g' p p' m t)

theorem Quad.complete (h : Quad C a b c d) (k : Fintype.card W ≤ 5) (rep : ¬Function.Injective C)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  obtain ⟨e,ae,be,ce,de⟩ := h.excess rep
  have neq (i j : W) (w : C i ≠ C j) : i ≠ j := fun m => w (congrArg C m)
  have five := Five.from_card k (neq _ _ h.ab) (neq _ _ h.ac) (neq _ _ h.da.symm) ae
    (neq _ _ h.bc) (neq _ _ h.db.symm) be (neq _ _ h.dc.symm) ce de
  obtain ⟨u,q,w⟩ := h.match_centers p p' h.nz t
  have row : AlignedRows C A (pull u B) := fun x => (w x).trans (pull_color C B u q x).symm
  have t' : ∀ F, Obs F → Score R C Z A F = Score R C Z (pull u B) F := by
    intro F o; rw [t F o,pull_score C B u q o]
  have iso := h.aligned five g (pull_simple g' u) p (pull_proper p' u q) row t'
  exact pull_fan iso ⟨u,q,fun _ _ => rfl⟩

/-- With at most five ordinary vertices, nonzero proper colors containing a line
determine the graph up to a color-preserving isomorphism. -/
theorem with_line (m : Fintype.card W ≤ 5) (n : ∀ x, C x ≠ nullC)
    (l : addC (C a) (C b) = C c)
    (g : Simple A) (g' : Simple B) (p : Proper C A) (p' : Proper C B)
    (t : ∀ F, Obs F → Score R C Z A F = Score R C Z B F) : Ciso C C A B := by
  classical
  by_cases rep : Function.Injective C
  · exact iso_of_eq C (distinct_line m rep n l g g' t)
  by_cases q : Three C (C a) (C b) (C c)
  · exact three_complete m n l q g g' p p' t
  unfold Three at q
  push_neg at q
  obtain ⟨d,da,db,dc⟩ := q
  have ab : C a ≠ C b := by intro i; rw [i,add_self] at l; exact n _ l.symm
  have ac : C a ≠ C c := by intro i; exact n b (inj _ (l.trans (i.symm.trans (zz _).symm)))
  have bc : C b ≠ C c := by
    intro i; rw [comm] at l; exact n a (inj _ (l.trans (i.symm.trans (zz _).symm)))
  have h : Quad C a b c d := ⟨l,ab,ac,bc,da,db,dc,n,
    Split.limited m rep a b c d ab ac da.symm bc db.symm dc.symm⟩
  exact h.complete m rep g g' p p' t

end LC.LM

/-! ## PMOptimal -/
namespace LC
namespace Split
open ZM

/-- A separated component of size r contributes r unchanged copies of
the nonzero component. Encode these copies by r extra isolated labels. -/
theorem independent (V W : Type) [Fintype V] [Fintype W] [DecidableEq W] :
    IndependentStep V W := by
  intro R C z A B r g h nz pr ps _ _ sm d _
  have k : Fintype.card W ≤ 5 := by omega
  by_cases s : Fresh C
  · exact no_line g h k nz pr ps s d
  unfold Fresh at s
  push_neg at s
  obtain ⟨a,b,_,c,l⟩ := s
  have un (x y) (e : rich C r x = rich C r y) : C x = C y :=
    funext fun i => congrFun e (.inl i)
  have n (x) : rich C r x ≠ LM.nullC := fun e => nz x (funext fun i => congrFun e (.inl i))
  have link : addC (rich C r a) (rich C r b) = rich C r c := by
    rw [rich,rich,rich,←emb_add,l]
  have p : LM.Proper (rich C r) A := fun x y e => pr x y (nz x) (un x y e)
  have q : LM.Proper (rich C r) B := fun x y e => ps x y (nz x) (un x y e)
  obtain ⟨u,t,v⟩ := LM.with_line k n link g h p q (extra d)
  exact ⟨u,fun x => un _ _ (t x),v⟩

theorem stable : StableStep := stable_of_independent independent
end Split

/-- Any prescribed set of at least two fixed labels suffices if at most
five vertices remain unlabelled. The centre of each card is hidden. -/
theorem bound_five : Bound 5 := Split.main_of_stable Split.stable

/-- The maximum uniform number of free vertices is exactly five. -/
theorem optimal (K : ℕ) : Bound K ↔ K ≤ 5 := by
  refine ⟨Exhibit.sharp K,?_⟩
  intro k V _ _ R G H r m
  exact bound_five V R G H r (m.trans k)

theorem bound_four : Bound 4 := (optimal 4).mpr (by omega)
theorem not_bound_six : ¬Bound 6 := fun h => by have := (optimal 6).mp h; omega

/-- For n ≥ 7 any prescribed set of at least n − 5 labels suffices. -/
theorem prescribed {V : Type} [Fintype V] [DecidableEq V] (R : V → Bool)
    (G H : Graph V) (n : 7 ≤ Fintype.card V) (size : Fintype.card V - 5 ≤ wt R)
    (g : Simple G) (h : Simple H) (d : Deck R G H) : Iso R G H := by
  have total : wt R + wt (fun i => !R i) = Fintype.card V := by
    have one (i : V) : (R i).toNat + (!R i).toNat = 1 := by cases R i <;> rfl
    simp only [wt,← Finset.sum_add_distrib,one,Finset.sum_const,Finset.card_univ,
      Nat.nsmul_eq_mul,Nat.mul_one]
  exact bound_five V R G H (by omega) (by omega) g h d

end LC

/-! ## UZProjection -/
namespace LC.Split.Project
open ZM

variable {W V : Type} [Fintype W] [Fintype V]
  {A B : Graph W} {C D : W → Col V} {R : V → Bool} {z : V → Col V} {r : ℕ}

/-- Colour multiplicities determine a projected weight. Only the union
of the two observed colour supports occurs in the sum. -/
theorem weight (L : Col V → Bool) (e : freq C = freq D) :
    wt (fun i => L (C i)) = wt (fun i => L (D i)) := by
  classical
  let S := Finset.univ.image C ∪ Finset.univ.image D
  have sum (T : W → Col V) (a : ∀ i, T i ∈ S) :
      wt (fun i => L (T i)) = ∑ b ∈ S, (L b).toNat * freq T b := by
    unfold wt freq
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    simp [a]
  rw [sum C (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      sum D (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),e]

omit [Fintype V] in
def changeAt (L : Col V → Bool) (C : W → Col V) (A : Graph W) (x : W) : ℤ :=
  (wt (fun y => L (pivotColors C A x y)) : ℤ) - wt (fun y => L (C y))

omit [Fintype V] in
theorem outside (L : Col V → Bool) (lin : ∀ a b, L (addC a b) = (L a ^^ L b))
    (A : Graph W) (x : W) (n : ¬L (C x) = true) : changeAt L C A x = 0 := by
  have h : (fun y => L (pivotColors C A x y)) = (fun y => L (C y)) := by
    funext y
    cases b : A x y <;> simp [pivotColors,b,lin,Bool.eq_false_iff.mpr n]
  simp [changeAt,h]

omit [Fintype V] in
theorem inside (L : Col V → Bool) (lin : ∀ a b, L (addC a b) = (L a ^^ L b))
    (A : Graph W) (x : {i // L (C i) = true}) :
    changeAt L C A x = (deg A x : ℤ) - 2 * deg (sub (fun i => L (C i) = true) A) x := by
  have h (y : W) :
      ((L (pivotColors C A x y)).toNat : ℤ) - (L (C y)).toNat =
      ((A x y).toNat : ℤ) - 2 * (if L (C y) = true then ((A x y).toNat : ℤ) else 0) := by
    cases b : A x y
    · simp [pivotColors,b]
    cases c : L (C y) <;> simp [pivotColors,b,lin,x.property,c]
  have eq := Finset.sum_subtype (p:=fun y => L (C y) = true)
    (F := inferInstanceAs (Fintype {y // L (C y) = true}))
    (Finset.univ.filter fun y => L (C y) = true) (by simp)
    (fun y => ((A x y).toNat : ℤ))
  simp only [changeAt,deg,wt,sub,Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,eq]

variable [DecidableEq W]

/-- Formula (2): testing the degree differences on the selected set by
any natural-valued function gives the same sum for both graphs. -/
theorem test (d : Residue R C z A B r)
    (L : Col V → Bool) (lin : ∀ a b, L (addC a b) = (L a ^^ L b)) (F : ℤ → ℕ) :
    (∑ i : {x // L (C x) = true},
      F ((deg A i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) A) i)) =
    ∑ i : {x // L (C x) = true},
      F ((deg B i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) B) i) := by
  obtain ⟨p,e⟩ := color_permute d
  have point (i : W) : changeAt L C A i = changeAt L C B (p i) := by
    unfold changeAt
    rw [weight L (e i)]
  have all : (∑ i, F (changeAt L C A i)) = ∑ i, F (changeAt L C B i) := by
    simp only [point]
    exact Equiv.sum_comp p (fun i => F (changeAt L C B i))
  let P := fun i => L (C i) = true
  rw [← Fintype.sum_subtype_add_sum_subtype P,
      ← Fintype.sum_subtype_add_sum_subtype P (fun i => F (changeAt L C B i))] at all
  have rest : (∑ i : {x // ¬ P x}, F (changeAt L C A i)) =
      ∑ i : {x // ¬ P x}, F (changeAt L C B i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [outside L lin A i i.property, outside L lin B i i.property]
  rw [rest] at all
  simpa only [P,inside L lin] using Nat.add_right_cancel all

theorem multiset (d : Residue R C z A B r)
    (L : Col V → Bool) (lin : ∀ a b, L (addC a b) = (L a ^^ L b)) :
    ∃ p : Equiv.Perm {x // L (C x) = true}, ∀ i : {x // L (C x) = true},
      (deg A i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) A) i =
      (deg B (p i) : ℤ) - 2 * deg (sub (fun x => L (C x) = true) B) (p i) := by
  exact perm_stat
    (fun i : {x // L (C x) = true} => (deg A i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) A) i)
    (fun i : {x // L (C x) = true} => (deg B i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) B) i)
    (test d L lin)

theorem equal (d : Equal R C z A B)
    (L : Col V → Bool) (lin : ∀ a b, L (addC a b) = (L a ^^ L b)) :
    ∃ p : Equiv.Perm {x // L (C x) = true}, ∀ i : {x // L (C x) = true},
      (deg A i : ℤ) - 2 * deg (sub (fun x => L (C x) = true) A) i =
      (deg B (p i) : ℤ) - 2 * deg (sub (fun x => L (C x) = true) B) (p i) := by
  have t : Residue R C z A B 0 := by
    intro f o
    simp only [Nat.zero_mul,Nat.add_zero,d f o]
  exact multiset t L lin

end LC.Split.Project

/-! ## PMExact -/
namespace LC

/-- Discarding some labels preserves a given matching of cards. -/
theorem Deck.weaken {V : Type} [DecidableEq V] {R S : V → Bool} {G H : Graph V}
    (h : Deck R G H) (sub : ∀ i, S i = true → R i = true) : Deck S G H := by
  obtain ⟨p,m⟩ := h
  refine ⟨p,fun x => ?_⟩
  obtain ⟨q,f,t⟩ := m x
  exact ⟨q,fun i hi => f i (sub i hi),t⟩

def AtOrder (n r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (R : V → Bool) (G H : Graph V),
    Fintype.card V = n → wt R = r → Simple G → Simple H → Deck R G H → Iso R G H

namespace Exhibit

theorem few_labels {r : ℕ} (hr : r ≤ 5) :
    ∃ R : X → Bool, wt R = r ∧ Deck R (pad prism) (pad wheel) := by
  let s := Finset.univ.filter (fun x => fix x = true)
  have cnt (f : X → Bool) : (Finset.univ.filter (fun x => f x = true)).card = wt f := by
    have h (x) : (f x).toNat = if f x then 1 else 0 := by cases f x <;> rfl
    simp only [wt,h,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have big : r ≤ s.card := by simpa only [s,cnt,numbers.1] using hr
  obtain ⟨t,sub,c⟩ := Finset.exists_subset_card_eq big
  let R : X → Bool := fun i => decide (i ∈ t)
  refine ⟨R,?_,same_deck.weaken ?_⟩
  · rw [←cnt]
    have eq : Finset.univ.filter (fun x => R x = true) = t := by ext; simp [R]
    rw [eq,c]
  intro i h
  exact (Finset.mem_filter.mp (sub (of_decide_eq_true h))).2

end Exhibit

/-- The least sufficient label count at order eleven equals six. -/
theorem eleven_threshold (r : ℕ) : AtOrder 11 r ↔ 6 ≤ r := by
  constructor
  · intro e
    by_contra bad
    obtain ⟨R,m,d⟩ := Exhibit.few_labels (r:=r) (by omega)
    obtain ⟨size,_,_,g,h,_,n⟩ := Exhibit.eleven
    exact n R (e Exhibit.X R _ _ size m g h d)
  intro l V _ _ R G H size m
  exact prescribed R G H (by omega) (by omega)

end LC

/-! ## Logical dependencies of all named theorems -/
#print axioms LC.Simple.lc_simple
#print axioms LC.keep
#print axioms LC.twice
#print axioms LC.Iso.symm
#print axioms LC.Deck.symm
#print axioms LC.Maps.complement
#print axioms LC.same_centre
#print axioms LC.wt_eq
#print axioms LC.Maps.degree
#print axioms LC.Exhibit.sw
#print axioms LC.Exhibit.dec_eq
#print axioms LC.Exhibit.xor_true_iff
#print axioms LC.Exhibit.prism_shape
#print axioms LC.Exhibit.move_base
#print axioms LC.Exhibit.move_preserves
#print axioms LC.Exhibit.rot_base
#print axioms LC.Exhibit.rot_preserves
#print axioms LC.Exhibit.hub
#print axioms LC.Exhibit.pad_simple
#print axioms LC.Exhibit.core
#print axioms LC.Exhibit.isolated
#print axioms LC.Exhibit.lift
#print axioms LC.Exhibit.lc_ren
#print axioms LC.Exhibit.at_prism
#print axioms LC.Exhibit.at_rim
#print axioms LC.Exhibit.match_back
#print axioms LC.Exhibit.same_deck
#print axioms LC.Exhibit.no_isolates
#print axioms LC.Exhibit.noniso
#print axioms LC.Exhibit.numbers
#print axioms LC.Exhibit.sharp
#print axioms LC.Exhibit.eleven
#print axioms LC.wt_le
#print axioms LC.wt_strict
#print axioms LC.lc_entry
#print axioms LC.common_dif
#print axioms LC.Iso.difEq
#print axioms LC.Iso.edge
#print axioms LC.edge_impossible
#print axioms LC.fixed_graph
#print axioms LC.fully_named
#print axioms LC.Iso.degree
#print axioms LC.not_adj
#print axioms LC.deg_fixed
#print axioms LC.refocus
#print axioms LC.common_count
#print axioms LC.deg_sum
#print axioms LC.shifted
#print axioms LC.isolated
#print axioms LC.compl_wt
#print axioms LC.same_wt
#print axioms LC.add_one
#print axioms LC.other
#print axioms LC.restrict_row
#print axioms LC.needs
#print axioms LC.parity_eq
#print axioms LC.nonsaturated
#print axioms LC.three
#print axioms LC.missing
#print axioms LC.cross
#print axioms LC.twin_obstruction
#print axioms LC.Maps.colors
#print axioms LC.Maps.whole
#print axioms LC.forcing
#print axioms LC.Maps.pull
#print axioms LC.larger_absurd
#print axioms LC.labeled_degrees
#print axioms LC.clq
#print axioms LC.small
#print axioms LC.weighted
#print axioms LC.col_sum
#print axioms LC.perm_stat
#print axioms LC.tag_sum
#print axioms LC.align
#print axioms LC.one_free
#print axioms LC.frame_inj
#print axioms LC.restrict_eq
#print axioms LC.Simple.part_simple
#print axioms LC.map_frames
#print axioms LC.transport
#print axioms LC.glue
#print axioms LC.card_free
#print axioms LC.align_frame
#print axioms LC.split_sum
#print axioms LC.row_eq
#print axioms LC.part_eq
#print axioms LC.mass_eq
#print axioms LC.signature_eq
#print axioms LC.balance
#print axioms LC.agree_cols
#print axioms LC.palette_pivot
#print axioms LC.palette_fixed
#print axioms LC.freq_eq
#print axioms LC.match_colors
#print axioms LC.freq_support
#print axioms LC.fresh_edge
#print axioms LC.separated_reconstruct
#print axioms LC.Shift.trans
#print axioms LC.Shift.selfU
#print axioms LC.Shift.EqAug.sym
#print axioms LC.Shift.EqAug.move
#print axioms LC.Shift.moment_inv
#print axioms LC.Shift.vol_cast
#print axioms LC.Shift.sq_cast
#print axioms LC.Shift.vol_inv
#print axioms LC.Shift.conservation
#print axioms LC.Shift.opposite
#print axioms LC.Shift.neighbors
#print axioms LC.Shift.at_least_three
#print axioms LC.Shift.pad_simple
#print axioms LC.Shift.pad_left
#print axioms LC.Shift.pad_right
#print axioms LC.Shift.pad_respect
#print axioms LC.Shift.pad_aug
#print axioms LC.Shift.pad_vol
#print axioms LC.Shift.pad_deg
#print axioms LC.Shift.pad_both
#print axioms LC.Shift.deg_lt
#print axioms LC.Shift.make_obstacle
#print axioms LC.Shift.Axis.zwSwap
#print axioms LC.Shift.Axis.yzSwap
#print axioms LC.Shift.Axis.xzSwap
#print axioms LC.Shift.Axis.xySwap
#print axioms LC.Shift.Axis.full
#print axioms LC.Shift.Axis.sum_int
#print axioms LC.Shift.Axis.cases
#print axioms LC.Shift.system_exists
#print axioms LC.Shift.bit_f
#print axioms LC.Shift.bit_t
#print axioms LC.Shift.bit_not
#print axioms LC.Shift.bit_and
#print axioms LC.Shift.bit_xor
#print axioms LC.Shift.bit_sq
#print axioms LC.Shift.bit_cube
#print axioms LC.Shift.bit_fourth
#print axioms LC.Shift.bit_sixth
#print axioms LC.Shift.bit_fifth
#print axioms LC.Shift.bit_nonneg
#print axioms LC.Shift.three_lower
#print axioms LC.nonsmaller
#print axioms LC.test_suffices
#print axioms LC.fit_refl
#print axioms LC.Pencil.to_bit
#print axioms LC.Pencil.le_one
#print axioms LC.Pencil.inject
#print axioms LC.Pencil.different
#print axioms LC.Pencil.bit_or
#print axioms LC.Pencil.hit_delta
#print axioms LC.Pencil.signature_bound
#print axioms LC.Pencil.Trio.full
#print axioms LC.Pencil.Trio.sum
#print axioms LC.Pencil.Trio.all
#print axioms LC.Pencil.Trio.edge_ext
#print axioms LC.Pencil.Trio.sig
#print axioms LC.Pencil.Trio.flipped
#print axioms LC.Pencil.Trio.pivot_count
#print axioms LC.Pencil.pivot_upper
#print axioms LC.Pencil.pivot_lower
#print axioms LC.Pencil.Trio.smaller
#print axioms LC.Pencil.Trio.reversal
#print axioms LC.Pencil.Trio.turn
#print axioms LC.Pencil.Trio.common
#print axioms LC.Pencil.Trio.same_size
#print axioms LC.Pencil.test_three
#print axioms LC.Pencil.pair_sig
#print axioms LC.Pencil.pair_flip
#print axioms LC.Pencil.pair_count
#print axioms LC.Pencil.pair_smaller
#print axioms LC.Pencil.test_two
#print axioms LC.bound_three
#print axioms LC.Obs.respects
#print axioms LC.palette_labeled
#print axioms LC.score_eq
#print axioms LC.score_agree
#print axioms LC.LM.Exterior.ext
#print axioms LC.LM.Insert.ext
#print axioms LC.LM.Insert.lc_ext
#print axioms LC.LM.Insert.missing
#print axioms LC.LM.obs_out
#print axioms LC.LM.diff
#print axioms LC.LM.Insert.internal_pivot
#print axioms LC.LM.Insert.external_pivot
#print axioms LC.LM.Insert.fixed_pivot
#print axioms LC.LM.fixed_out
#print axioms LC.LM.pair_change
#print axioms LC.LM.charge_sum
#print axioms LC.LM.out_ordinary
#print axioms LC.LM.outside_eq
#print axioms LC.LM.no_full
#print axioms LC.LM.full_impossible
#print axioms LC.Pure.split_wt
#print axioms LC.Pure.clique_simple
#print axioms LC.Pure.clique_deg
#print axioms LC.Pure.clique_mass
#print axioms LC.Pure.inside_clique
#print axioms LC.Pure.flip_count
#print axioms LC.Pure.ordinary_count
#print axioms LC.Pure.tri_rotate
#print axioms LC.Pure.tri_same
#print axioms LC.Pure.bit_mul
#print axioms LC.Pure.Fill.edge
#print axioms LC.Pure.Fill.degree
#print axioms LC.Pure.Fill.volume
#print axioms LC.Pure.Fill.old_hit
#print axioms LC.Pure.Fill.new_hit
#print axioms LC.Pure.Fill.off
#print axioms LC.Pure.Fill.fork_count
#print axioms LC.Pure.Fill.tri_split
#print axioms LC.Pure.Fill.tri_mixed
#print axioms LC.Pure.Fill.tri_last
#print axioms LC.Pure.Fill.cycle_count
#print axioms LC.Pure.Fill.formula_five
#print axioms LC.Pure.score_mass
#print axioms LC.Pure.Fill.inside_change
#print axioms LC.Pure.Fill.marked_gain
#print axioms LC.Pure.Fill.small_gain
#print axioms LC.Pure.Fill.force_three
#print axioms LC.LM.add_comm
#print axioms LC.LM.add_invol
#print axioms LC.LM.add_self
#print axioms LC.LM.add_null
#print axioms LC.LM.outside_iff
#print axioms LC.LM.shift_span
#print axioms LC.LM.Circuit.exterior
#print axioms LC.LM.Circuit.weight
#print axioms LC.LM.Circuit.marked
#print axioms LC.LM.Circuit.line
#print axioms LC.LM.Circuit.out_of_full
#print axioms LC.LM.triangle_impossible
#print axioms LC.LM.Five.rot
#print axioms LC.LM.Five.sum
#print axioms LC.LM.Five.small
#print axioms LC.LM.Two.rot
#print axioms LC.LM.Two.ab_sum
#print axioms LC.LM.Two.ac_sum
#print axioms LC.LM.Two.exterior_sum
#print axioms LC.LM.Two.exterior_sum'
#print axioms LC.LM.Two.circuit
#print axioms LC.LM.Two.avoid
#print axioms LC.LM.Two.sep
#print axioms LC.LM.Two.card_s
#print axioms LC.LM.Two.no_add
#print axioms LC.LM.source_loss
#print axioms LC.LM.weighted
#print axioms LC.LM.probe_same
#print axioms LC.LM.probe_ne
#print axioms LC.LM.Two.constraint
#print axioms LC.LM.SameCross.symm
#print axioms LC.LM.Two.tag_d
#print axioms LC.LM.Two.tag_e
#print axioms LC.LM.Two.tag_a
#print axioms LC.LM.Two.pivot_tag
#print axioms LC.LM.count_not
#print axioms LC.LM.count_and
#print axioms LC.LM.count_xor
#print axioms LC.LM.count_mul
#print axioms LC.LM.expose_expand
#print axioms LC.LM.Two.exposure_delta
#print axioms LC.LM.positive_delta
#print axioms LC.LM.Two.swap_fixed
#print axioms LC.LM.Two.no_swap
#print axioms LC.LM.obs_empty
#print axioms LC.LM.Two.none_left
#print axioms LC.LM.Two.full_right
#print axioms LC.LM.pivot_full
#print axioms LC.LM.pair_survives
#print axioms LC.LM.Two.flip_full
#print axioms LC.LM.Two.no_both
#print axioms LC.LM.SameLine.symm
#print axioms LC.LM.SameCross.rot
#print axioms LC.LM.SameLine.by_mono
#print axioms LC.LM.Edge_class
#print axioms LC.LM.Five.unique
#print axioms LC.LM.Two.no_single
#print axioms LC.LM.Two.complete
#print axioms LC.LM.Five.from_card
#print axioms LC.LM.Circuit.notin
#print axioms LC.LM.Circuit.rot
#print axioms LC.LM.Circuit.pair
#print axioms LC.LM.One.five
#print axioms LC.LM.One.no_more
#print axioms LC.LM.One.leftover
#print axioms LC.LM.One.fresh
#print axioms LC.LM.One.distinct
#print axioms LC.LM.One.pairs
#print axioms LC.LM.One.popular
#print axioms LC.LM.One.other_edges
#print axioms LC.LM.cut_sum
#print axioms LC.LM.cut_square
#print axioms LC.LM.Circuit.sum3
#print axioms LC.LM.Circuit.size
#print axioms LC.LM.One.synchronize
#print axioms LC.LM.Circuit.test
#print axioms LC.LM.Circuit.fill
#print axioms LC.LM.Circuit.eq
#print axioms LC.LM.One.complete
#print axioms LC.LM.distinct_line
#print axioms LC.ZM.comm
#print axioms LC.ZM.assoc
#print axioms LC.ZM.zz
#print axioms LC.ZM.zzz
#print axioms LC.ZM.dup
#print axioms LC.ZM.cancel
#print axioms LC.ZM.cancel'
#print axioms LC.ZM.inj
#print axioms LC.ZM.moved
#print axioms LC.ZM.zero_sum
#print axioms LC.ZM.cnt_nonneg
#print axioms LC.ZM.cnt_mem
#print axioms LC.ZM.cnt_sum
#print axioms LC.ZM.swap_indicator
#print axioms LC.ZM.shift
#print axioms LC.ZM.center_nz
#print axioms LC.ZM.post_center
#print axioms LC.Split.iso_ext
#print axioms LC.Split.pair_cards
#print axioms LC.Split.sub_simple
#print axioms LC.Split.restrict_iso
#print axioms LC.Split.restrict_sum
#print axioms LC.Split.marked_zero
#print axioms LC.Split.stationary
#print axioms LC.Split.proper
#print axioms LC.Split.stationary_card
#print axioms LC.Split.cross_card
#print axioms LC.Split.apart_transfer
#print axioms LC.Shift.inc2
#print axioms LC.Shift.inc3
#print axioms LC.Shift.inc4
#print axioms LC.Shift.even_complete
#print axioms LC.Shift.degree_four
#print axioms LC.Shift.degree_three_edge
#print axioms LC.Shift.one_of_pair
#print axioms LC.Shift.degree_three_independent
#print axioms LC.Shift.v_two
#print axioms LC.Shift.degree_two_critical
#print axioms LC.Shift.degree_two_common
#print axioms LC.Shift.degree_two
#print axioms LC.Shift.bit_zero
#print axioms LC.Shift.degree_three
#print axioms LC.Shift.no_obstacle
#print axioms LC.Shift.monotone_recovery
#print axioms LC.Shift.uncolored_five
#print axioms LC.Split.sub_lc
#print axioms LC.Split.divide_sum
#print axioms LC.Split.view_zero
#print axioms LC.Split.zero_iso
#print axioms LC.Split.view_nonzero
#print axioms LC.Split.residue
#print axioms LC.cancelC
#print axioms LC.missing_color
#print axioms LC.same_row
#print axioms LC.paired
#print axioms LC.no_six
#print axioms LC.cancel_three
#print axioms LC.row_force
#print axioms LC.no_line_iso
#print axioms LC.Split.join
#print axioms LC.Split.color_permute
#print axioms LC.Split.fresh_step
#print axioms LC.Split.detached_step
#print axioms LC.Split.emb_add
#print axioms LC.Split.add_score
#print axioms LC.Split.extra
#print axioms LC.Split.injective_step
#print axioms LC.Split.transfer
#print axioms LC.Split.local_balance
#print axioms LC.Split.neighbor_iff
#print axioms LC.Split.cross_pair
#print axioms LC.Split.scarce
#print axioms LC.Split.singleton_zero
#print axioms LC.Split.two_exhaust
#print axioms LC.Split.far
#print axioms LC.Split.no_neighbor
#print axioms LC.Split.neighbor_match
#print axioms LC.Split.limited
#print axioms LC.Split.link_expand
#print axioms LC.Split.link_symm
#print axioms LC.Split.totals
#print axioms LC.Split.link_total
#print axioms LC.Split.anti
#print axioms LC.Split.Four.made_eq
#print axioms LC.Split.Four.totals_eq
#print axioms LC.Split.links_diag
#print axioms LC.Split.Four.force
#print axioms LC.Split.isolated_sum
#print axioms LC.Split.force_links
#print axioms LC.Split.link_single
#print axioms LC.Split.neigh_single
#print axioms LC.Split.align_single
#print axioms LC.LM.OnLine.post
#print axioms LC.LM.center_fixed
#print axioms LC.LM.OnLine.rigid
#print axioms LC.LM.match_frequencies
#print axioms LC.LM.OnLine.match_centers
#print axioms LC.LM.pull_simple
#print axioms LC.LM.pull_proper
#print axioms LC.LM.pull_color
#print axioms LC.LM.pull_score
#print axioms LC.LM.Fan.distinct
#print axioms LC.LM.three_on
#print axioms LC.LM.Fan.line
#print axioms LC.LM.transfer
#print axioms LC.LM.AlignedRows.balance
#print axioms LC.LM.nb_single
#print axioms LC.LM.Fan.rows
#print axioms LC.LM.Fan.degree
#print axioms LC.LM.Fan.total
#print axioms LC.LM.pair_same
#print axioms LC.LM.pair_up
#print axioms LC.LM.Fan.canonical
#print axioms LC.LM.Fan.match_rows
#print axioms LC.LM.Fan.find
#print axioms LC.LM.score_iso
#print axioms LC.LM.pull_fan
#print axioms LC.LM.Fan.no_gain
#print axioms LC.LM.Fan.aligned
#print axioms LC.LM.Fan.complete
#print axioms LC.LM.Grid.rot
#print axioms LC.LM.Rect.rot
#print axioms LC.LM.Grid.geom
#print axioms LC.LM.Grid.line
#print axioms LC.LM.Grid.single
#print axioms LC.LM.Grid.row_iff
#print axioms LC.LM.cells_rot
#print axioms LC.LM.Five.size
#print axioms LC.LM.Five.degree_a
#print axioms LC.LM.Five.degree_b
#print axioms LC.LM.Five.degree_c
#print axioms LC.LM.Five.total_mass
#print axioms LC.LM.Five.cycles
#print axioms LC.LM.Grid.fixed_inside
#print axioms LC.LM.Grid.nb_col
#print axioms LC.LM.Grid.side
#print axioms LC.Split.project_neigh
#print axioms LC.Split.deg_pro
#print axioms LC.Split.cycles_pro
#print axioms LC.Split.opposite
#print axioms LC.Split.make_switch
#print axioms LC.Split.Switch.transpose
#print axioms LC.Split.Switch.sep
#print axioms LC.Split.Switch.rect
#print axioms LC.Split.Switch.flip_left
#print axioms LC.Split.Switch.exterior
#print axioms LC.Split.Switch.solve
#print axioms LC.Split.align_profile
#print axioms LC.Split.few
#print axioms LC.Split.same_profile
#print axioms LC.Split.inside_pro
#print axioms LC.Split.pull_res
#print axioms LC.Split.ord_pro
#print axioms LC.Split.no_line
#print axioms LC.ZM.cnt_relabel
#print axioms LC.ZM.second
#print axioms LC.ZM.no_six
#print axioms LC.ZM.two_points
#print axioms LC.ZM.ends
#print axioms LC.ZM.where_diff
#print axioms LC.ZM.paired_differences
#print axioms LC.ZM.pivot_parity
#print axioms LC.ZM.signature_parity
#print axioms LC.ZM.even_except
#print axioms LC.ZM.no_path
#print axioms LC.ZM.Four.left
#print axioms LC.ZM.Four.right
#print axioms LC.ZM.Away.fixed
#print axioms LC.ZM.Four.fold
#print axioms LC.ZM.Four.cross
#print axioms LC.ZM.first_colors
#print axioms LC.ZM.first_when
#print axioms LC.ZM.first_separates
#print axioms LC.ZM.difference_swap
#print axioms LC.ZM.gap_shape
#print axioms LC.ZM.double_of_match
#print axioms LC.ZM.Double.orbit
#print axioms LC.ZM.Double.base
#print axioms LC.ZM.Double.limit
#print axioms LC.ZM.Double.requirement
#print axioms LC.ZM.Double.unit_change
#print axioms LC.ZM.Outside.left
#print axioms LC.ZM.Outside.right
#print axioms LC.ZM.Double.outside_limit
#print axioms LC.ZM.Double.outside
#print axioms LC.ZM.act_zero
#print axioms LC.ZM.active_free
#print axioms LC.ZM.pivot_clique
#print axioms LC.ZM.unit_of_diff
#print axioms LC.ZM.pivot_freq
#print axioms LC.ZM.active_pair
#print axioms LC.ZM.first_equal
#print axioms LC.ZM.twins_equal
#print axioms LC.ZM.align_cols
#print axioms LC.ZM.same_first
#print axioms LC.ZM.Fork.both
#print axioms LC.ZM.Fork.tail
#print axioms LC.ZM.same_reduction
#print axioms LC.ZM.post_iso
#print axioms LC.ZM.merge_iso
#print axioms LC.ZM.reverse_center
#print axioms LC.ZM.center_kept
#print axioms LC.ZM.inverse_color
#print axioms LC.ZM.equal_frequency
#print axioms LC.ZM.active_reduction
#print axioms LC.ZM.opp_simple
#print axioms LC.ZM.Fork.centers
#print axioms LC.ZM.Fork.inner
#print axioms LC.ZM.Fork.outer
#print axioms LC.ZM.Fork.paired
#print axioms LC.ZM.Fork.outside_edges
#print axioms LC.ZM.Fork.even
#print axioms LC.ZM.Fork.separated
#print axioms LC.ZM.forced_partner
#print axioms LC.ZM.Fork.parity
#print axioms LC.ZM.Fork.need_tail
#print axioms LC.ZM.Fork.signature_row
#print axioms LC.ZM.Fork.base
#print axioms LC.ZM.Fork.pattern
#print axioms LC.ZM.Fork.tail_shape
#print axioms LC.ZM.obs_mass
#print axioms LC.ZM.fork_mass
#print axioms LC.ZM.sum4
#print axioms LC.ZM.sum5
#print axioms LC.ZM.mass4
#print axioms LC.ZM.mass5
#print axioms LC.ZM.flip_simple
#print axioms LC.ZM.Base.orient4
#print axioms LC.ZM.Base.impossible4
#print axioms LC.ZM.Base.orient5
#print axioms LC.ZM.Base.isolated
#print axioms LC.ZM.Base.attached
#print axioms LC.ZM.OffPattern.rev
#print axioms LC.ZM.Base.rev
#print axioms LC.ZM.Tail.rev
#print axioms LC.ZM.Base.off_orient
#print axioms LC.ZM.Base.triangle
#print axioms LC.ZM.Base.opposite
#print axioms LC.ZM.Base.off_false
#print axioms LC.ZM.Base.off_impossible
#print axioms LC.ZM.Fork.proj
#print axioms LC.ZM.impossible_fork
#print axioms LC.ZM.matching_active
#print axioms LC.ZM.same_active
#print axioms LC.ZM.Cross.flip
#print axioms LC.ZM.alpha_diff
#print axioms LC.ZM.Cross.double
#print axioms LC.ZM.Cross.ri
#print axioms LC.ZM.to_cross
#print axioms LC.ZM.signature_rows
#print axioms LC.ZM.Cross.signature_i
#print axioms LC.ZM.Cross.active_double
#print axioms LC.ZM.Two.reverse
#print axioms LC.ZM.Two.first
#print axioms LC.ZM.Two.last
#print axioms LC.ZM.Two.off
#print axioms LC.ZM.Two.left
#print axioms LC.ZM.Two.right
#print axioms LC.ZM.Cross.bits
#print axioms LC.ZM.Cross.stable
#print axioms LC.ZM.Cross.degree
#print axioms LC.ZM.Two.loss
#print axioms LC.ZM.Two.loss_pair
#print axioms LC.ZM.Cross.neighbors
#print axioms LC.ZM.more
#print axioms LC.ZM.fill5
#print axioms LC.ZM.Full.left
#print axioms LC.ZM.full_mask
#print axioms LC.ZM.full_full
#print axioms LC.ZM.full_two
#print axioms LC.ZM.unit_nonzero
#print axioms LC.ZM.Cross.edge_pair
#print axioms LC.ZM.Cross.no_full
#print axioms LC.ZM.Cross.two
#print axioms LC.ZM.loss_set
#print axioms LC.ZM.Double.bound
#print axioms LC.ZM.Cross.limit_act
#print axioms LC.ZM.no_unit_sum
#print axioms LC.ZM.Cross.nonadj
#print axioms LC.ZM.twin_card
#print axioms LC.ZM.Cross.pair_sum
#print axioms LC.ZM.Cross.no_twins
#print axioms LC.ZM.at_collision
#print axioms LC.ZM.Cross.collision
#print axioms LC.ZM.Cross.overlap
#print axioms LC.ZM.gain
#print axioms LC.ZM.Cross.shared_color
#print axioms LC.ZM.impossible_cross
#print axioms LC.ZM.active_iso
#print axioms LC.Split.stable_of_counterexample
#print axioms LC.Split.main_of_stable
#print axioms LC.Split.leaves_move
#print axioms LC.Split.PairCross.pair
#print axioms LC.Split.PairCross.full
#print axioms LC.Split.PairCross.mono
#print axioms LC.Split.PairCross.one
#print axioms LC.Split.PairCross.unique
#print axioms LC.Split.PairCross.leaves
#print axioms LC.Split.PairCross.read
#print axioms LC.Split.PairCross.recover
#print axioms LC.Split.Triad.Frame3.nx
#print axioms LC.Split.Triad.Frame3.vy
#print axioms LC.Split.Triad.Frame3.xy
#print axioms LC.Split.Triad.Frame3.swap
#print axioms LC.Split.Triad.Frame3.single
#print axioms LC.Split.Triad.Frame3.pair
#print axioms LC.Split.Triad.frame
#print axioms LC.Split.Triad.Frame3.mixed
#print axioms LC.Split.Triad.Frame3.one
#print axioms LC.Split.Triad.Frame3.ordinary
#print axioms LC.Split.Triad.Frame3.incidence
#print axioms LC.Split.Triad.aligned
#print axioms LC.Split.single_of_one
#print axioms LC.Split.Single.off
#print axioms LC.Split.Triad.point
#print axioms LC.Split.Triad.glue_one
#print axioms LC.Split.three_one_mixed
#print axioms LC.Split.Anchor.Base.count
#print axioms LC.Split.Anchor.Base.on
#print axioms LC.Split.Anchor.Base.partner
#print axioms LC.Split.Anchor.Base.active
#print axioms LC.Split.Anchor.Base.unique
#print axioms LC.Split.Anchor.Base.many
#print axioms LC.Split.Anchor.Base.new_center
#print axioms LC.Split.Anchor.Base.new_leaf
#print axioms LC.Split.Anchor.different_move
#print axioms LC.Split.Anchor.leaf_move
#print axioms LC.Split.Anchor.deficit
#print axioms LC.Split.Anchor.deficit_center
#print axioms LC.Split.Anchor.freq_move
#print axioms LC.Split.Anchor.no_marked
#print axioms LC.Split.Anchor.center
#print axioms LC.Split.Anchor.invert
#print axioms LC.Split.Anchor.direct
#print axioms LC.Split.Anchor.external
#print axioms LC.Split.single_binary
#print axioms LC.LM.bit_le
#print axioms LC.LM.fl_le
#print axioms LC.LM.Side.plus
#print axioms LC.LM.Side.symm
#print axioms LC.LM.fall_add
#print axioms LC.LM.fall_le
#print axioms LC.LM.row_gain
#print axioms LC.LM.tri_le_cells
#print axioms LC.LM.tri_le_flags
#print axioms LC.LM.side_gain
#print axioms LC.LM.Five.forks_gain
#print axioms LC.LM.Five.ordinary_gain
#print axioms LC.LM.Grid.mark_gain
#print axioms LC.LM.Grid.no_increase
#print axioms LC.LM.Grid.to_balanced
#print axioms LC.LM.Balanced.symm
#print axioms LC.LM.Balanced.rot
#print axioms LC.LM.Balanced.mass_eq
#print axioms LC.LM.Balanced.fixed
#print axioms LC.LM.Balanced.ordinary_eq
#print axioms LC.LM.Five.pivot_inside
#print axioms LC.LM.Five.swap_rows
#print axioms LC.LM.Grid.swap_rows
#print axioms LC.LM.Rect.swap_rows
#print axioms LC.LM.inspect_obs
#print axioms LC.LM.Grid.postA
#print axioms LC.LM.Balanced.swap_rows
#print axioms LC.LM.Balanced.pivot_eq
#print axioms LC.LM.Balanced.force_tie
#print axioms LC.Split.Anchor.Fan.row
#print axioms LC.Split.Anchor.Fan.col
#print axioms LC.Split.Anchor.Fan.other
#print axioms LC.Split.Anchor.Fan.equal_rows
#print axioms LC.Split.Anchor.Fan.opposite_rows
#print axioms LC.Split.Anchor.outside_delta
#print axioms LC.Split.Anchor.singleton_external
#print axioms LC.Split.Anchor.third
#print axioms LC.Split.Anchor.fan_of
#print axioms LC.Split.Anchor.Fan.one
#print axioms LC.Split.Anchor.Fan.constant_row
#print axioms LC.Split.Anchor.Fan.solve
#print axioms LC.Split.Anchor.single_step
#print axioms LC.Shift.Axis.coords
#print axioms LC.Shift.Axis.positions
#print axioms LC.Shift.Axis.map_edges
#print axioms LC.Split.Monochrome.Layout.nx
#print axioms LC.Split.Monochrome.Layout.ny
#print axioms LC.Split.Monochrome.Layout.swapZ
#print axioms LC.Split.Monochrome.Layout.swapY
#print axioms LC.Split.Monochrome.Layout.swapV
#print axioms LC.Split.Monochrome.initial
#print axioms LC.Split.Monochrome.Layout.balance
#print axioms LC.Split.Monochrome.Layout.balX
#print axioms LC.Split.Monochrome.Layout.balY
#print axioms LC.Split.Monochrome.none
#print axioms LC.Split.Monochrome.double
#print axioms LC.Split.Monochrome.alternate
#print axioms LC.Split.Monochrome.segment
#print axioms LC.Split.Monochrome.endpoint
#print axioms LC.Split.Monochrome.has_edge
#print axioms LC.Split.Monochrome.classify
#print axioms LC.Split.Monochrome.flag_iff
#print axioms LC.Split.Monochrome.flag_nonzero
#print axioms LC.Split.Monochrome.flag_change
#print axioms LC.Split.Monochrome.stat_inv
#print axioms LC.Split.Monochrome.stat_fixed
#print axioms LC.Split.Monochrome.total_eq
#print axioms LC.Split.Monochrome.Shape.measured
#print axioms LC.Split.Monochrome.bMax
#print axioms LC.Split.Monochrome.bEq
#print axioms LC.Split.Monochrome.sep
#print axioms LC.Split.Monochrome.distinguish
#print axioms LC.Split.Monochrome.identify
#print axioms LC.Split.Monochrome.Glue
#print axioms LC.Split.three_two_same
#print axioms LC.Split.Triad.attach
#print axioms LC.Split.Triad.pivot_flag
#print axioms LC.Split.Triad.Two.table
#print axioms LC.Split.Triad.Two.read
#print axioms LC.Split.Triad.Two.iso
#print axioms LC.Split.three_two_mixed
#print axioms LC.Split.crossed
#print axioms LC.Split.stable_of_independent
#print axioms LC.LM.Grid.nb_b
#print axioms LC.LM.Grid.nb_a
#print axioms LC.LM.Balanced.change_flags
#print axioms LC.LM.Balanced.swap_sums
#print axioms LC.LM.Balanced.side_sums
#print axioms LC.LM.Balanced.profiles
#print axioms LC.LM.pull_nb
#print axioms LC.LM.pull_ord
#print axioms LC.LM.nb_neigh
#print axioms LC.LM.matching
#print axioms LC.LM.Grid.complete
#print axioms LC.LM.classify_three
#print axioms LC.LM.three_complete
#print axioms LC.LM.Quad.rot
#print axioms LC.LM.Quad.inner
#print axioms LC.LM.Quad.add
#print axioms LC.LM.Quad.missing
#print axioms LC.LM.Quad.no_four
#print axioms LC.LM.negative_has
#print axioms LC.LM.Quad.rigid
#print axioms LC.LM.Quad.match_centers
#print axioms LC.LM.nb_missing
#print axioms LC.LM.Quad.outer_fixed
#print axioms LC.LM.Quad.inner_fixed
#print axioms LC.LM.Circuit.sync
#print axioms LC.LM.Circuit.done
#print axioms LC.LM.Quad.outer
#print axioms LC.LM.Five.sumZ
#print axioms LC.LM.ord_count
#print axioms LC.LM.Trade.ord_diff
#print axioms LC.LM.Trade.volume
#print axioms LC.LM.Trade.inside_eq
#print axioms LC.LM.Trade.fixed_eq
#print axioms LC.LM.Trade.ends
#print axioms LC.LM.Trade.iso
#print axioms LC.LM.Five.flipFirst
#print axioms LC.LM.Quad.replaceFirst
#print axioms LC.LM.Quad.singles
#print axioms LC.LM.bool_change
#print axioms LC.LM.iso_of_eq
#print axioms LC.LM.iso_inverse
#print axioms LC.LM.Quad.pair
#print axioms LC.LM.Quad.once
#print axioms LC.LM.Quad.trade
#print axioms LC.LM.Quad.inner_complete
#print axioms LC.LM.Five.cycle
#print axioms LC.LM.Quad.excess
#print axioms LC.LM.Quad.aligned
#print axioms LC.LM.Quad.complete
#print axioms LC.LM.with_line
#print axioms LC.Split.independent
#print axioms LC.Split.stable
#print axioms LC.bound_five
#print axioms LC.optimal
#print axioms LC.bound_four
#print axioms LC.not_bound_six
#print axioms LC.prescribed
#print axioms LC.Split.Project.weight
#print axioms LC.Split.Project.outside
#print axioms LC.Split.Project.inside
#print axioms LC.Split.Project.test
#print axioms LC.Split.Project.multiset
#print axioms LC.Split.Project.equal
#print axioms LC.Deck.weaken
#print axioms LC.Exhibit.few_labels
#print axioms LC.eleven_threshold

