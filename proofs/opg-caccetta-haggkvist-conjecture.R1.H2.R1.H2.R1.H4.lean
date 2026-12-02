import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Tauto
/-!
# Caccetta–Häggkvist for minimum outdegree six

CHSix.six_all proves the fixed-degree case for arbitrary finite loopless digraphs.
The radius-two and radius-three obstructions are proved by short-cycle geometry, double
counting and bounded finite arithmetic. The published degree-six manuscript at
https://github.com/joshp123/solve-a-maths-problem-dont-care-which-make-no-mistakes/blob/ec9fc66e5f3b59ea961e5045bca3b8698613489d/paper/manuscript.md
identified the critical orders and several of the local configurations. Our argument
replaces its SAT certificates. We also use the classical small-degree theorem of Shen
and breadth-first lemmas adapted from Carter Leffen's merged degree-three proof.

The first 43 modules are adapted from OpenAI's Lean proof of Seymour's second
neighborhood conjecture (https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SecondNeighborhood,
source revision 3344da59991ed94f9ba711217b29c1d760badfa6). The source is distributed
under Apache-2.0. The modules have been concatenated and ported to Lean 4.33.1.
-/
-- Credit: @patrickhompe
-- Agent: codex
-- Model: gpt-6.2-astra
-- Source module: OAI.Combinatorics.SecondNeighborhood.Model
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

structure IsOriented (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

variable [Fintype V] [DecidableEq V]

noncomputable section

def firstNeighbors (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (r v)

def secondNeighbors (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def GoodVertex (r : V → V → Prop) (v : V) : Prop :=
  (firstNeighbors r v).card ≤ (secondNeighbors r v).card

end

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Basic
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

theorem IsOriented.of_asymmetric {r : V → V → Prop}
    (h : ∀ {u v}, r u v → ¬ r v u) : IsOriented r where
  loopless _ hv := h hv hv
  asymmetric := h

theorem IsOriented.mono {r s : V → V → Prop}
    (hr : IsOriented r) (h : ∀ u v, s u v → r u v) : IsOriented s where
  loopless v hv := hr.loopless v (h v v hv)
  asymmetric huv hvu := hr.asymmetric (h _ _ huv) (h _ _ hvu)

variable [Fintype V] [DecidableEq V]

noncomputable section

def image (r : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, r x y)

def SecondNeighborhoodConjecture (r : V → V → Prop) : Prop :=
  ∃ v, GoodVertex r v

omit [DecidableEq V] in
@[simp] theorem mem_image {r : V → V → Prop} {S : Finset V} {y : V} :
    y ∈ image r S ↔ ∃ x ∈ S, r x y := by
  classical
  simp [image]

omit [DecidableEq V] in
@[simp] theorem mem_firstNeighbors {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  classical
  simp [firstNeighbors]

@[simp] theorem mem_secondNeighbors {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp [secondNeighbors]

omit [DecidableEq V] in
@[simp] theorem image_empty (r : V → V → Prop) : image r ∅ = ∅ := by
  classical
  ext y
  simp

omit [DecidableEq V] in
@[simp] theorem image_singleton (r : V → V → Prop) (v : V) :
    image r {v} = firstNeighbors r v := by
  classical
  ext y
  simp

omit [DecidableEq V] in
theorem image_mono (r : V → V → Prop) {S T : Finset V} (h : S ⊆ T) :
    image r S ⊆ image r T := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x, h hx, hxy⟩

omit [DecidableEq V] in
theorem image_relation_mono {r s : V → V → Prop}
    (h : ∀ x y, r x y → s x y) (S : Finset V) : image r S ⊆ image s S := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x, hx, h x y hxy⟩

@[simp] theorem image_union (r : V → V → Prop) (S T : Finset V) :
    image r (S ∪ T) = image r S ∪ image r T := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (mem_image.mpr ⟨x, hx, hxy⟩))
    · exact Finset.mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hx, hxy⟩))
  · intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, Finset.mem_union.mpr (Or.inl hx), hxy⟩
    · obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, Finset.mem_union.mpr (Or.inr hx), hxy⟩

omit [DecidableEq V] in
theorem image_univ_eq_univ (r : V → V → Prop) (h : ∀ v, ∃ u, r u v) :
    image r Finset.univ = Finset.univ := by
  classical
  ext y
  constructor
  · intro _
    exact Finset.mem_univ y
  · intro _
    obtain ⟨x, hxy⟩ := h y
    exact mem_image.mpr ⟨x, Finset.mem_univ x, hxy⟩

omit [DecidableEq V] in
theorem firstNeighbors_subset_image {r : V → V → Prop} {S : Finset V}
    {v : V} (hv : v ∈ S) : firstNeighbors r v ⊆ image r S := by
  intro w hw
  exact mem_image.mpr ⟨v, hv, mem_firstNeighbors.mp hw⟩

omit [DecidableEq V] in
@[simp] theorem self_not_mem_firstNeighbors {r : V → V → Prop}
    (hr : IsOriented r) (v : V) : v ∉ firstNeighbors r v := by
  intro hv
  exact hr.loopless v (mem_firstNeighbors.mp hv)

@[simp] theorem self_not_mem_secondNeighbors (r : V → V → Prop) (v : V) :
    v ∉ secondNeighbors r v := by
  intro hv
  exact (mem_secondNeighbors.mp hv).1 rfl

theorem first_second_disjoint (r : V → V → Prop) (v : V) :
    Disjoint (firstNeighbors r v) (secondNeighbors r v) := by
  apply Finset.disjoint_left.mpr
  intro w hfirst hsecond
  exact (mem_secondNeighbors.mp hsecond).2.1 (mem_firstNeighbors.mp hfirst)

omit [Fintype V] [DecidableEq V] in
theorem no_two_step_self {r : V → V → Prop} (hr : IsOriented r) (v : V) :
    ¬ ∃ u, r v u ∧ r u v := by
  rintro ⟨u, hvu, huv⟩
  exact hr.asymmetric hvu huv

omit [DecidableEq V] in
theorem mem_image_image_singleton {r : V → V → Prop} {v w : V} :
    w ∈ image r (image r {v}) ↔ ∃ u, r v u ∧ r u w := by
  classical
  simp

theorem secondNeighbors_eq_image_sdiff {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    secondNeighbors r v = image r (image r {v}) \ image r {v} := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨_, hnot, hpath⟩ := mem_secondNeighbors.mp hw
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_image_image_singleton.mpr hpath, ?_⟩
    simpa using hnot
  · intro hw
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hw
    have hpath' := mem_image_image_singleton.mp hpath
    apply mem_secondNeighbors.mpr
    refine ⟨?_, ?_, hpath'⟩
    · intro heq
      subst w
      exact no_two_step_self hr v hpath'
    · simpa using hnot

omit [DecidableEq V] in
theorem sink_firstNeighbors_eq_empty {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : firstNeighbors r v = ∅ := by
  classical
  ext w
  simp [hsink w]

theorem sink_secondNeighbors_eq_empty {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : secondNeighbors r v = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨_, _, u, hvu, _⟩ := mem_secondNeighbors.mp hw
  exact hsink u hvu

theorem sink_goodVertex {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : GoodVertex r v := by
  unfold GoodVertex
  rw [sink_firstNeighbors_eq_empty hsink, Finset.card_empty]
  exact Nat.zero_le _

theorem exists_sink_implies_conjecture {r : V → V → Prop}
    (hsink : ∃ v, ∀ w, ¬ r v w) : SecondNeighborhoodConjecture r := by
  obtain ⟨v, hv⟩ := hsink
  exact ⟨v, sink_goodVertex hv⟩

end
end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.ReductionCore
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

def Counterexample (r : V → V → Prop) : Prop :=
  ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card

noncomputable def arcSet (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMinimal (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → Counterexample s →
    (arcSet r).card ≤ (arcSet s).card

def NonemptyBoundary (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (image r S \ S).Nonempty

def SubsetDeficit (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (image r (image r S) \ image r S).card < (image r S \ S).card

def PositiveIndegree (r : V → V → Prop) : Prop :=
  ∀ v, ∃ u, r u v

def StrictSubsetGrowth (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    S.card + (image r (image r S)).card < 2 * (image r S).card

omit [DecidableEq V] in
@[simp] theorem mem_arcSet {r : V → V → Prop} {p : V × V} :
    p ∈ arcSet r ↔ r p.1 p.2 := by
  classical
  simp [arcSet]

omit [DecidableEq V] in
theorem arcSet_mono {r s : V → V → Prop}
    (h : ∀ ⦃u v⦄, r u v → s u v) : arcSet r ⊆ arcSet s := by
  intro p hp
  exact mem_arcSet.mpr (h (mem_arcSet.mp hp))

theorem counterexample_iff_not_conjecture (r : V → V → Prop) :
    Counterexample r ↔ ¬ SecondNeighborhoodConjecture r := by
  classical
  simp only [Counterexample, SecondNeighborhoodConjecture, GoodVertex,
    not_exists, not_le]

theorem Counterexample.first_nonempty {r : V → V → Prop}
    (h : Counterexample r) (v : V) : (firstNeighbors r v).Nonempty := by
  apply Finset.card_pos.mp
  exact lt_of_le_of_lt (Nat.zero_le _) (h v)

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Reindex
namespace OAI

namespace SeymourSecondNeighborhood

variable {V W : Type*}

def reindex (e : V ≃ W) (r : V → V → Prop) : W → W → Prop :=
  fun x y => r (e.symm x) (e.symm y)

theorem isOriented_reindex (e : V ≃ W) {r : V → V → Prop}
    (hr : IsOriented r) : IsOriented (reindex e r) where
  loopless w := hr.loopless (e.symm w)
  asymmetric hxy hyx := hr.asymmetric hxy hyx

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem mem_firstNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (v w : W) :
    w ∈ firstNeighbors (reindex e r) v ↔
      e.symm w ∈ firstNeighbors r (e.symm v) := by
  simp only [mem_firstNeighbors, reindex]

@[simp] theorem mem_secondNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (v w : W) :
    w ∈ secondNeighbors (reindex e r) v ↔
      e.symm w ∈ secondNeighbors r (e.symm v) := by
  simp only [mem_secondNeighbors, reindex]
  constructor
  · rintro ⟨hneq, hnot, u, hvu, huw⟩
    exact ⟨fun heq => hneq (e.symm.injective heq), hnot, e.symm u, hvu, huw⟩
  · rintro ⟨hneq, hnot, u, hvu, huw⟩
    refine ⟨fun heq => hneq (congrArg e.symm heq), hnot, e u, ?_, ?_⟩
    · simpa only [Equiv.symm_apply_apply] using hvu
    · simpa only [Equiv.symm_apply_apply] using huw

omit [DecidableEq V] [DecidableEq W] in
theorem firstNeighbors_reindex (e : V ≃ W) (r : V → V → Prop) (w : W) :
    firstNeighbors (reindex e r) w =
      (firstNeighbors r (e.symm w)).map e.toEmbedding := by
  ext v
  simp only [Finset.mem_map_equiv, mem_firstNeighbors_reindex]

theorem secondNeighbors_reindex (e : V ≃ W) (r : V → V → Prop) (w : W) :
    secondNeighbors (reindex e r) w =
      (secondNeighbors r (e.symm w)).map e.toEmbedding := by
  ext v
  simp only [Finset.mem_map_equiv, mem_secondNeighbors_reindex]

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem card_firstNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (w : W) :
    (firstNeighbors (reindex e r) w).card =
      (firstNeighbors r (e.symm w)).card := by
  rw [firstNeighbors_reindex, Finset.card_map]

@[simp] theorem card_secondNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (w : W) :
    (secondNeighbors (reindex e r) w).card =
      (secondNeighbors r (e.symm w)).card := by
  rw [secondNeighbors_reindex, Finset.card_map]

theorem counterexample_reindex (e : V ≃ W) {r : V → V → Prop}
    (h : Counterexample r) : Counterexample (reindex e r) := by
  intro w
  rw [card_secondNeighbors_reindex, card_firstNeighbors_reindex]
  exact h (e.symm w)

theorem counterexample_reindex_iff (e : V ≃ W) (r : V → V → Prop) :
    Counterexample (reindex e r) ↔ Counterexample r := by
  constructor
  · intro h v
    have hv := h (e v)
    simpa only [card_secondNeighbors_reindex, card_firstNeighbors_reindex,
      Equiv.symm_apply_apply] using hv
  · exact counterexample_reindex e

theorem exists_counterexample_fin {r : V → V → Prop}
    (hr : IsOriented r) (h : Counterexample r) :
    ∃ s : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop,
      IsOriented s ∧ Counterexample s := by
  exact ⟨reindex (Fintype.equivFin V) r,
    isOriented_reindex (Fintype.equivFin V) hr,
    counterexample_reindex (Fintype.equivFin V) h⟩

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MinimalCounterexample
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

def induced (r : V → V → Prop) (S : Finset V) : S → S → Prop :=
  fun x y => r x.val y.val

omit [Fintype V] [DecidableEq V] in
theorem isOriented_induced {r : V → V → Prop} (hr : IsOriented r)
    (S : Finset V) : IsOriented (induced r S) where
  loopless x := hr.loopless x.val
  asymmetric hxy hyx := hr.asymmetric hxy hyx

omit [DecidableEq V] in
theorem firstNeighbors_induced_map {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (firstNeighbors (induced r S) v).map
      (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) = firstNeighbors r v.val := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp hw
    change z.val = w at hzw
    subst w
    have hz' : induced r S v z := mem_firstNeighbors.mp hz
    exact mem_firstNeighbors.mpr hz'
  · intro hw
    have hvw := mem_firstNeighbors.mp hw
    have hwS : w ∈ S := hclosed (mem_image.mpr ⟨v.val, v.property, hvw⟩)
    exact Finset.mem_map.mpr ⟨⟨w, hwS⟩, mem_firstNeighbors.mpr hvw, rfl⟩

theorem secondNeighbors_induced_map {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (secondNeighbors (induced r S) v).map
      (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) = secondNeighbors r v.val := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp hw
    change z.val = w at hzw
    subst w
    obtain ⟨hne, hnr, u, hvu, huz⟩ := mem_secondNeighbors.mp hz
    apply mem_secondNeighbors.mpr
    refine ⟨?_, hnr, ⟨u.val, hvu, huz⟩⟩
    intro heq
    exact hne (Subtype.ext heq)
  · intro hw
    obtain ⟨hne, hnr, u, hvu, huw⟩ := mem_secondNeighbors.mp hw
    have huS : u ∈ S := hclosed (mem_image.mpr ⟨v.val, v.property, hvu⟩)
    have hwS : w ∈ S := hclosed (mem_image.mpr ⟨u, huS, huw⟩)
    apply Finset.mem_map.mpr
    refine ⟨⟨w, hwS⟩, mem_secondNeighbors.mpr ?_, rfl⟩
    refine ⟨?_, hnr, ⟨⟨u, huS⟩, hvu, huw⟩⟩
    intro heq
    exact hne (congrArg Subtype.val heq)

omit [DecidableEq V] in
theorem card_firstNeighbors_induced {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (firstNeighbors (induced r S) v).card = (firstNeighbors r v.val).card := by
  rw [← firstNeighbors_induced_map hclosed v, Finset.card_map]

theorem card_secondNeighbors_induced {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (secondNeighbors (induced r S) v).card = (secondNeighbors r v.val).card := by
  rw [← secondNeighbors_induced_map hclosed v, Finset.card_map]

theorem counterexample_induced {r : V → V → Prop} (hbad : Counterexample r)
    {S : Finset V} (hclosed : image r S ⊆ S) : Counterexample (induced r S) := by
  intro v
  rw [card_secondNeighbors_induced hclosed v, card_firstNeighbors_induced hclosed v]
  exact hbad v.val

def OrderMinimal (_r : V → V → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : Fin n → Fin n → Prop,
    IsOriented s → Counterexample s → Fintype.card V ≤ n

theorem OrderMinimal.nonemptyBoundary {r : V → V → Prop}
    (hmin : OrderMinimal r) (hr : IsOriented r) (hbad : Counterexample r) :
    NonemptyBoundary r := by
  classical
  intro S hS hproper
  by_contra hboundary
  have hclosed : image r S ⊆ S := by
    intro w hw
    by_contra hwS
    exact hboundary ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwS⟩⟩
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hpos : 0 < Fintype.card S := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hS
  have hle := hmin (Fintype.card S) hpos (reindex e (induced r S))
    (isOriented_reindex e (isOriented_induced hr S))
    (counterexample_reindex e (counterexample_induced hbad hclosed))
  have hlt : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe]
    exact (Finset.card_lt_iff_ne_univ S).mpr hproper
  exact (not_le_of_gt hlt) hle

theorem NonemptyBoundary.positiveIndegree {r : V → V → Prop}
    (hboundary : NonemptyBoundary r) (hr : IsOriented r)
    (hbad : Counterexample r) : PositiveIndegree r := by
  classical
  intro v
  obtain ⟨w, hvw⟩ := hbad.first_nonempty v
  have hvw' := mem_firstNeighbors.mp hvw
  have hwv : w ≠ v := by
    intro heq
    subst w
    exact hr.loopless v hvw'
  have hnonempty : (Finset.univ.erase v : Finset V).Nonempty :=
    ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩⟩
  have hproper : (Finset.univ.erase v : Finset V) ≠ Finset.univ := by
    intro heq
    have hv : v ∈ (Finset.univ.erase v : Finset V) := heq.symm ▸ Finset.mem_univ v
    exact Finset.notMem_erase v Finset.univ hv
  obtain ⟨x, hx⟩ := hboundary (Finset.univ.erase v) hnonempty hproper
  obtain ⟨hximage, hxnot⟩ := Finset.mem_sdiff.mp hx
  have hxv : x = v := by
    by_contra hne
    exact hxnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
  obtain ⟨u, _, hux⟩ := mem_image.mp hximage
  exact ⟨u, hxv ▸ hux⟩

theorem exists_minimal_counterexample [Nonempty V] {r : V → V → Prop}
    (hr : IsOriented r) (hbad : Counterexample r) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → Fin n → Prop,
      IsOriented s ∧ Counterexample s ∧ ArcMinimal s ∧
        NonemptyBoundary s ∧ PositiveIndegree s := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ s : Fin n → Fin n → Prop,
    IsOriented s ∧ Counterexample s
  have hex : ∃ n, P n := by
    refine ⟨Fintype.card V, Fintype.card_pos_iff.mpr inferInstance,
      reindex (Fintype.equivFin V) r, ?_, ?_⟩
    · exact isOriented_reindex (Fintype.equivFin V) hr
    · exact counterexample_reindex (Fintype.equivFin V) hbad
  let n := Nat.find hex
  obtain ⟨hn, t, ht, htb⟩ := Nat.find_spec hex
  have harcs : ∃ a : ℕ, ∃ s : Fin n → Fin n → Prop,
      IsOriented s ∧ Counterexample s ∧ (arcSet s).card = a :=
    ⟨(arcSet t).card, t, ht, htb, rfl⟩
  obtain ⟨s, hs, hsb, hscard⟩ := Nat.find_spec harcs
  have hsmin : ArcMinimal s := by
    intro u hu hub
    rw [hscard]
    exact Nat.find_min' harcs ⟨u, hu, hub, rfl⟩
  have hsorder : OrderMinimal s := by
    intro k hk u hu hub
    simpa only [Fintype.card_fin] using (Nat.find_min' hex ⟨hk, u, hu, hub⟩)
  have hboundary := hsorder.nonemptyBoundary hs hsb
  exact ⟨n, hn, s, hs, hsb, hsmin, hboundary,
    hboundary.positiveIndegree hs hsb⟩

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.SubsetAugmentation
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [DecidableEq V]

theorem strict_deficit_of_augmentation (E : Finset V) (hE : E.Nonempty)
    (g : Finset V → ℕ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧
        g (T ∪ Q) < g T + Q.card) :
    g E < E.card := by
  classical
  let feasible := E.powerset.filter fun T => T = ∅ ∨ g T < T.card
  have hfeasible : feasible.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [feasible]
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image feasible Finset.card hfeasible
  have hTE : T ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hinvariant : T = ∅ ∨ g T < T.card := (Finset.mem_filter.mp hT).2
  have hgle : g T ≤ T.card := by
    rcases hinvariant with ht | ht
    · subst T
      simp [hempty]
    · exact Nat.le_of_lt ht
  have heq : T = E := by
    by_contra hne
    obtain ⟨Q, hQnonempty, hQ, hstep⟩ := step T hTE hne
    have hdisjoint : Disjoint T Q := by
      apply Finset.disjoint_left.mpr
      intro v hvT hvQ
      exact (Finset.mem_sdiff.mp (hQ hvQ)).2 hvT
    have hcard : (T ∪ Q).card = T.card + Q.card :=
      Finset.card_union_of_disjoint hdisjoint
    have hunion : T ∪ Q ⊆ E := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hTE hv
      · exact (Finset.mem_sdiff.mp (hQ hv)).1
    have hstrict : g (T ∪ Q) < (T ∪ Q).card := by
      rw [hcard]
      omega
    have hnew : T ∪ Q ∈ feasible := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr hunion, Or.inr hstrict⟩
    have hmax' := hmax (T ∪ Q) hnew
    have hpos : 0 < Q.card := Finset.card_pos.mpr hQnonempty
    omega
  rcases hinvariant with hempty' | hstrict
  · have : E = ∅ := heq.symm.trans hempty'
    exact (hE.ne_empty this).elim
  · simpa only [heq] using hstrict

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Deletion
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def deficitPotential (r : V → V → Prop) (S T : Finset V) : ℕ :=
  (image r T \ ((image r S ∩ S) ∪ T)).card

@[simp] theorem deficitPotential_empty (r : V → V → Prop) (S : Finset V) :
    deficitPotential r S ∅ = 0 := by
  classical
  simp [deficitPotential]

omit [Fintype V] in

private theorem card_add_loss_le_card_add_gain
    (old new loss gain : Finset V) (hloss : loss ⊆ old)
    (hdisjoint : Disjoint loss new) (hgain : new \ old ⊆ gain) :
    new.card + loss.card ≤ old.card + gain.card := by
  classical
  have hsubset : new ⊆ (old \ loss) ∪ gain := by
    intro x hx
    by_cases hxo : x ∈ old
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_sdiff.mpr
      refine ⟨hxo, ?_⟩
      intro hxl
      exact Finset.disjoint_left.mp hdisjoint hxl hx
    · exact Finset.mem_union.mpr (Or.inr (hgain (Finset.mem_sdiff.mpr ⟨hx, hxo⟩)))
  have hcard := (Finset.card_le_card hsubset).trans
    (Finset.card_union_le (old \ loss) gain)
  have hpartition := Finset.card_sdiff_add_card_eq_card hloss
  omega

private theorem image_sdiff_union_card_balance (r : V → V → Prop)
    (I T Q : Finset V) (hdisjoint : Disjoint Q (I ∪ T)) :
    (image r (T ∪ Q) \ (I ∪ (T ∪ Q))).card + (Q ∩ image r T).card =
      (image r T \ (I ∪ T)).card +
        (image r Q \ (I ∪ T ∪ Q ∪ image r T)).card := by
  classical
  let A := image r T \ (I ∪ T)
  let C := image r Q \ (I ∪ T ∪ Q ∪ image r T)
  have hsplit : image r (T ∪ Q) \ (I ∪ (T ∪ Q)) = (A \ Q) ∪ C := by
    ext x
    simp only [A, C, image_union, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hpieces : Disjoint (A \ Q) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, C, Finset.mem_sdiff, Finset.mem_union] at hx hy
    tauto
  have hinter : A ∩ Q = Q ∩ image r T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxQ⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hxQ, (Finset.mem_sdiff.mp hxA).1⟩
    · intro hx
      obtain ⟨hxQ, hximage⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_inter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨hximage, ?_⟩, hxQ⟩
      exact Finset.disjoint_left.mp hdisjoint hxQ
  have hpartition := Finset.card_sdiff_add_card_inter A Q
  rw [hinter] at hpartition
  rw [hsplit, Finset.card_union_of_disjoint hpieces]
  change (A \ Q).card + C.card + (Q ∩ image r T).card = A.card + C.card
  omega

theorem deficitPotential_step (r : V → V → Prop) (hr : IsOriented r)
    (hcounter : Counterexample r) (hminimal : ArcMinimal r)
    (S T : Finset V) (hT : T ⊆ image r S \ S)
    (hproper : T ≠ image r S \ S) :
    ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ (image r S \ S) \ T ∧
      deficitPotential r S (T ∪ Q) < deficitPotential r S T + Q.card := by
  classical
  let I := image r S ∩ S
  let E := image r S \ S
  let s : V → V → Prop := fun x y => r x y ∧ ¬ (x ∈ S ∧ y ∈ E \ T)
  have hs : IsOriented s := hr.mono (fun _ _ h => h.1)
  have hremain : (E \ T).Nonempty := by
    by_contra hn
    have hET : E ⊆ T := by
      intro y hy
      by_contra hyT
      exact hn ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
    exact hproper (Finset.Subset.antisymm hT hET)
  obtain ⟨b, hb⟩ := hremain
  have hbE := (Finset.mem_sdiff.mp hb).1
  have hbimage := (Finset.mem_sdiff.mp hbE).1
  obtain ⟨a, haS, hab⟩ := mem_image.mp hbimage
  have harcSubset : arcSet s ⊆ arcSet r := by
    apply arcSet_mono
    intro x y hxy
    exact hxy.1
  have harcStrict : (arcSet s).card < (arcSet r).card := by
    apply Finset.card_lt_card
    refine ⟨harcSubset, ?_⟩
    intro hreverse
    have habmem : (a, b) ∈ arcSet r := mem_arcSet.mpr hab
    have hsab : s a b := mem_arcSet.mp (hreverse habmem)
    exact hsab.2 ⟨haS, hb⟩
  have hnotCounter : ¬ Counterexample s := by
    intro hc
    exact (Nat.not_le_of_lt harcStrict) (hminimal s hs hc)
  have hgood : ∃ v, (firstNeighbors s v).card ≤ (secondNeighbors s v).card := by
    by_contra hn
    apply hnotCounter
    intro v
    exact Nat.lt_of_not_ge (fun hv => hn ⟨v, hv⟩)
  obtain ⟨v, hvGood⟩ := hgood
  have hlost : ∃ q, r v q ∧ ¬ s v q := by
    by_contra hn
    have hkeep : ∀ q, r v q → s v q := by
      intro q hvq
      by_contra hsfalse
      exact hn ⟨q, hvq, hsfalse⟩
    have hfirst : firstNeighbors r v ⊆ firstNeighbors s v := by
      intro q hq
      exact mem_firstNeighbors.mpr (hkeep q (mem_firstNeighbors.mp hq))
    have hsecond : secondNeighbors s v ⊆ secondNeighbors r v := by
      intro w hw
      obtain ⟨hwv, hnsvw, u, hsvu, hsuw⟩ := mem_secondNeighbors.mp hw
      apply mem_secondNeighbors.mpr
      exact ⟨hwv, (fun hvw => hnsvw (hkeep w hvw)), u, hsvu.1, hsuw.1⟩
    have hfirstCard := Finset.card_le_card hfirst
    have hsecondCard := Finset.card_le_card hsecond
    have hvBad := hcounter v
    omega
  obtain ⟨q, hvq, hnsvq⟩ := hlost
  have hcut : v ∈ S ∧ q ∈ E \ T := by
    by_contra hn
    exact hnsvq ⟨hvq, hn⟩
  have hvS := hcut.1
  let Q := firstNeighbors r v ∩ (E \ T)
  have hQnonempty : Q.Nonempty :=
    ⟨q, Finset.mem_inter.mpr ⟨mem_firstNeighbors.mpr hvq, hcut.2⟩⟩
  have hQsubset : Q ⊆ E \ T := by
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  have hQfirst : Q ⊆ firstNeighbors r v := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have hQdisjoint : Disjoint Q (I ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hxQ hxIT
    obtain ⟨hxE, hxnotT⟩ := Finset.mem_sdiff.mp (hQsubset hxQ)
    have hxnotS := (Finset.mem_sdiff.mp hxE).2
    rcases Finset.mem_union.mp hxIT with hxI | hxT
    · exact hxnotS (Finset.mem_inter.mp hxI).2
    · exact hxnotT hxT
  have hfirstEq : firstNeighbors s v = firstNeighbors r v \ Q := by
    ext x
    constructor
    · intro hx
      have hsx := mem_firstNeighbors.mp hx
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_firstNeighbors.mpr hsx.1, ?_⟩
      intro hxQ
      exact hsx.2 ⟨hvS, hQsubset hxQ⟩
    · intro hx
      obtain ⟨hxr, hxnotQ⟩ := Finset.mem_sdiff.mp hx
      apply mem_firstNeighbors.mpr
      refine ⟨mem_firstNeighbors.mp hxr, ?_⟩
      rintro ⟨_, hxET⟩
      exact hxnotQ (Finset.mem_inter.mpr ⟨hxr, hxET⟩)
  have hfirstCard : (firstNeighbors s v).card + Q.card = (firstNeighbors r v).card := by
    rw [hfirstEq]
    exact Finset.card_sdiff_add_card_eq_card hQfirst
  have hfirstCover : firstNeighbors r v ⊆ (I ∪ T) ∪ Q := by
    intro x hx
    have hximage := firstNeighbors_subset_image hvS hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hximage, hxS⟩))))
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxT)))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hximage, hxS⟩, hxT⟩⟩))
  have hfirstNewCover : firstNeighbors s v ⊆ I ∪ T := by
    intro x hx
    rw [hfirstEq] at hx
    obtain ⟨hxr, hxnotQ⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hfirstCover hxr) with hxIT | hxQ
    · exact hxIT
    · exact False.elim (hxnotQ hxQ)
  have hsourceCover : ∀ u ∈ S, ∀ x, s u x → x ∈ I ∪ T := by
    intro u huS x hsux
    have hximage : x ∈ image r S := mem_image.mpr ⟨u, huS, hsux.1⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hximage, hxS⟩))
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union.mpr (Or.inr hxT)
      · exact False.elim (hsux.2 ⟨huS,
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hximage, hxS⟩, hxT⟩⟩)
  have hpathCover : ∀ x, (∃ u, s v u ∧ s u x) → x ∈ (I ∪ T) ∪ image r T := by
    intro x hx
    obtain ⟨u, hsvu, hsux⟩ := hx
    rcases Finset.mem_union.mp (hfirstNewCover (mem_firstNeighbors.mpr hsvu)) with huI | huT
    · exact Finset.mem_union.mpr
        (Or.inl (hsourceCover u (Finset.mem_inter.mp huI).2 x hsux))
    · exact Finset.mem_union.mpr (Or.inr (mem_image.mpr ⟨u, huT, hsux.1⟩))
  let B := Q ∩ image r T
  let C := image r Q \ (I ∪ T ∪ Q ∪ image r T)
  have hgain : secondNeighbors s v \ secondNeighbors r v ⊆ B := by
    intro x hx
    obtain ⟨hxnew, hxnotOld⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxv, hnsvx, u, hsvu, hsux⟩ := mem_secondNeighbors.mp hxnew
    have hrvx : r v x := by
      by_contra hn
      exact hxnotOld (mem_secondNeighbors.mpr ⟨hxv, hn, u, hsvu.1, hsux.1⟩)
    have hxcut : v ∈ S ∧ x ∈ E \ T := by
      by_contra hn
      exact hnsvx ⟨hrvx, hn⟩
    have hxQ : x ∈ Q := Finset.mem_inter.mpr ⟨mem_firstNeighbors.mpr hrvx, hxcut.2⟩
    apply Finset.mem_inter.mpr
    refine ⟨hxQ, ?_⟩
    rcases Finset.mem_union.mp (hpathCover x ⟨u, hsvu, hsux⟩) with hxIT | hximage
    · exact False.elim (Finset.disjoint_left.mp hQdisjoint hxQ hxIT)
    · exact hximage
  have hloss : C ⊆ secondNeighbors r v := by
    intro x hx
    obtain ⟨hximage, hxnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨u, huQ, hrux⟩ := mem_image.mp hximage
    have hrvu := mem_firstNeighbors.mp (hQfirst huQ)
    apply mem_secondNeighbors.mpr
    refine ⟨?_, ?_, u, hrvu, hrux⟩
    · intro hxv
      subst x
      exact hr.asymmetric hrvu hrux
    · intro hrvx
      exact hxnot (Finset.mem_union.mpr
        (Or.inl (hfirstCover (mem_firstNeighbors.mpr hrvx))))
  have hlossDisjoint : Disjoint C (secondNeighbors s v) := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxnew
    have hxnot := (Finset.mem_sdiff.mp hxC).2
    have hxcover := hpathCover x (mem_secondNeighbors.mp hxnew).2.2
    apply hxnot
    rcases Finset.mem_union.mp hxcover with hxIT | hximage
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxIT)))
    · exact Finset.mem_union.mpr (Or.inr hximage)
  have hsecondCard := card_add_loss_le_card_add_gain
    (secondNeighbors r v) (secondNeighbors s v) C B hloss hlossDisjoint hgain
  have hbalance : deficitPotential r S (T ∪ Q) + B.card =
      deficitPotential r S T + C.card := by
    exact image_sdiff_union_card_balance r I T Q hQdisjoint
  have hvBad := hcounter v
  refine ⟨Q, hQnonempty, hQsubset, ?_⟩
  omega

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.SubsetDeficit
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deficitPotential_terminal (r : V → V → Prop) (S : Finset V) :
    deficitPotential r S (image r S \ S) =
      (image r (image r S) \ image r S).card := by
  classical
  have hsplit : (image r S ∩ S) ∪ (image r S \ S) = image r S := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_inter.mp hv).1
      · exact (Finset.mem_sdiff.mp hv).1
    · intro hv
      by_cases hs : v ∈ S
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hv, hs⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hv, hs⟩))
  unfold deficitPotential
  rw [hsplit]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, hu, huv⟩ := mem_image.mp hpath
    exact Finset.mem_sdiff.mpr
      ⟨mem_image.mpr ⟨u, (Finset.mem_sdiff.mp hu).1, huv⟩, hnot⟩
  · intro hv
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, hu, huv⟩ := mem_image.mp hpath
    have huS : u ∉ S := by
      intro huS
      exact hnot (mem_image.mpr ⟨u, huS, huv⟩)
    exact Finset.mem_sdiff.mpr
      ⟨mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, huv⟩, hnot⟩

theorem subsetDeficit_of_minimal {r : V → V → Prop}
    (hr : IsOriented r) (hcounter : Counterexample r)
    (hminimal : ArcMinimal r) (hboundary : NonemptyBoundary r) :
    SubsetDeficit r := by
  classical
  intro S hS hproper
  have hE := hboundary S hS hproper
  have hg : deficitPotential r S (image r S \ S) < (image r S \ S).card := by
    apply strict_deficit_of_augmentation (image r S \ S) hE
      (deficitPotential r S)
    · simp [deficitPotential]
    · intro T hT hTproper
      exact deficitPotential_step r hr hcounter hminimal S T hT hTproper
  rw [deficitPotential_terminal] at hg
  exact hg

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.TransitiveBlowup
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

def blowup (r : V → V → Prop) (m : ℕ) : (V × Fin m) → (V × Fin m) → Prop :=
  fun p q => r p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem blowup_isOriented {r : V → V → Prop} (hr : IsOriented r) (m : ℕ) :
    IsOriented (blowup r m) := by
  constructor
  · intro p hp
    rcases hp with hp | ⟨_, hp⟩
    · exact hr.loopless p.1 hp
    · exact (lt_irrefl p.2) hp
  · intro p q hpq hqp
    rcases hpq with hpq | ⟨heq, hlt⟩
    · rcases hqp with hqp | ⟨heq, _⟩
      · exact hr.asymmetric hpq hqp
      · apply hr.loopless p.1
        simpa only [heq] using hpq
    · rcases hqp with hqp | ⟨_, hgt⟩
      · apply hr.loopless q.1
        simpa only [heq] using hqp
      · exact (not_lt_of_gt hlt) hgt

theorem blowup_positiveIndegree {r : V → V → Prop}
    (hi : PositiveIndegree r) (m : ℕ) : PositiveIndegree (blowup r m) := by
  intro p
  obtain ⟨v, hv⟩ := hi p.1
  exact ⟨(v, p.2), Or.inl hv⟩

variable [Fintype V] [DecidableEq V]

theorem blowup_mem_image_of_mem_base_image {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) {p : V × Fin m}
    (hp : p.1 ∈ image r (U.image Prod.fst)) : p ∈ image (blowup r m) U := by
  classical
  obtain ⟨v, hv, hvp⟩ := mem_image.mp hp
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hv
  apply mem_image.mpr
  refine ⟨q, hq, Or.inl ?_⟩
  simpa only [hqv] using hvp

theorem blowup_boundary_product_subset {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    (image r (U.image Prod.fst) \ U.image Prod.fst).product Finset.univ ⊆
      image (blowup r m) U \ U := by
  classical
  intro p hp
  obtain ⟨hpA, hpS⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
  refine Finset.mem_sdiff.mpr ⟨blowup_mem_image_of_mem_base_image U hpA, ?_⟩
  intro hpU
  exact hpS (Finset.mem_image.mpr ⟨p, hpU, rfl⟩)

theorem blowup_second_sdiff_subset {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    image (blowup r m) (image (blowup r m) U) \ image (blowup r m) U ⊆
      (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).product
        Finset.univ := by
  classical
  intro z hz
  obtain ⟨hzY, hzX⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨y, hyX, hyz⟩ := mem_image.mp hzY
  obtain ⟨x, hxU, hxy⟩ := mem_image.mp hyX
  have hxS : x.1 ∈ U.image Prod.fst := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
  have hzA : z.1 ∉ image r (U.image Prod.fst) := by
    intro hzA
    exact hzX (blowup_mem_image_of_mem_base_image U hzA)
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨?_, hzA⟩, Finset.mem_univ _⟩
  rcases hxy with hxy | ⟨hxy, hxylt⟩
  · rcases hyz with hyz | ⟨hyz, _⟩
    · exact mem_image.mpr ⟨y.1, mem_image.mpr ⟨x.1, hxS, hxy⟩, hyz⟩
    · exact False.elim (hzA (mem_image.mpr ⟨x.1, hxS, by
        simpa only [hyz] using hxy⟩))
  · rcases hyz with hyz | ⟨hyz, hyzlt⟩
    · exact False.elim (hzA (mem_image.mpr ⟨x.1, hxS, by
        simpa only [hxy] using hyz⟩))
    · apply False.elim
      apply hzX
      exact mem_image.mpr ⟨x, hxU, Or.inr ⟨hxy.trans hyz, lt_trans hxylt hyzlt⟩⟩

theorem blowup_fst_injOn_sdiff {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    Set.InjOn Prod.fst (↑(U \ image (blowup r m) U) : Set (V × Fin m)) := by
  classical
  intro p hp q hq hpq
  apply Prod.ext hpq
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · apply (Finset.mem_sdiff.mp hq).2
    exact mem_image.mpr ⟨p, (Finset.mem_sdiff.mp hp).1, Or.inr ⟨hpq, hij⟩⟩
  · apply (Finset.mem_sdiff.mp hp).2
    exact mem_image.mpr ⟨q, (Finset.mem_sdiff.mp hq).1, Or.inr ⟨hpq.symm, hij⟩⟩

theorem blowup_source_sdiff_card_le {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    (U \ image (blowup r m) U).card ≤ Fintype.card V := by
  classical
  have hcard : (U \ image (blowup r m) U).card ≤ (Finset.univ : Finset V).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Finset.mem_univ _
    · exact blowup_fst_injOn_sdiff U
  simpa only [Finset.card_univ] using hcard

theorem card_add_card_lt_twice_of_sdiff {α : Type*} [DecidableEq α]
    (U X Y : Finset α)
    (h : (U \ X).card + (Y \ X).card < (X \ U).card) :
    U.card + Y.card < 2 * X.card := by
  have hUX := Finset.card_sdiff_add_card U X
  have hXU := Finset.card_sdiff_add_card X U
  rw [Finset.union_comm X U] at hXU
  have hY : Y.card ≤ (Y \ X).card + X.card :=
    Finset.card_le_card_sdiff_add_card
  omega

theorem blowup_image_eq_univ_of_full_support {r : V → V → Prop} {m : ℕ}
    (hi : PositiveIndegree r) (U : Finset (V × Fin m))
    (hS : U.image Prod.fst = Finset.univ) : image (blowup r m) U = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro p
  apply blowup_mem_image_of_mem_base_image U
  obtain ⟨v, hv⟩ := hi p.1
  apply mem_image.mpr
  refine ⟨v, ?_, hv⟩
  rw [hS]
  exact Finset.mem_univ _

theorem blowup_strictSubsetGrowth {r : V → V → Prop} {m : ℕ}
    (_hr : IsOriented r) (hi : PositiveIndegree r) (hd : SubsetDeficit r)
    (hm : Fintype.card V < m) : StrictSubsetGrowth (blowup r m) := by
  classical
  intro U hU hUproper
  by_cases hS : U.image Prod.fst = Finset.univ
  · have hX := blowup_image_eq_univ_of_full_support hi U hS
    have hUcard : U.card < (Finset.univ : Finset (V × Fin m)).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hUproper⟩
    have hYcard : (image (blowup r m) (image (blowup r m) U)).card ≤
        (Finset.univ : Finset (V × Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [hX] at hYcard ⊢
    omega
  · have hSne : (U.image Prod.fst).Nonempty := by
      obtain ⟨p, hp⟩ := hU
      exact ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hdef := hd (U.image Prod.fst) hSne hS
    have hgain :
        (image (blowup r m) (image (blowup r m) U) \ image (blowup r m) U).card ≤
          (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card * m := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_second_sdiff_subset (r := r) U))
    have hloss :
        (image r (U.image Prod.fst) \ U.image Prod.fst).card * m ≤
          (image (blowup r m) U \ U).card := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_boundary_product_subset (r := r) U))
    have hsource := blowup_source_sdiff_card_le (r := r) U
    have hamp :
        (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card * m + m ≤
          (image r (U.image Prod.fst) \ U.image Prod.fst).card * m := by
      have hstep :
          ((image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card + 1) * m ≤
            (image r (U.image Prod.fst) \ U.image Prod.fst).card * m :=
        Nat.mul_le_mul_right m (Nat.succ_le_of_lt hdef)
      simpa only [Nat.add_mul, Nat.one_mul] using hstep
    apply card_add_card_lt_twice_of_sdiff
    omega

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Reduction
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem counterexample_reduction {r : V → V → Prop}
    (hr : IsOriented r) (hcounter : Counterexample r) :
    ∃ n : ℕ, 0 < n ∧
      ∃ g : (Fin n × Fin (n + 1)) → (Fin n × Fin (n + 1)) → Prop,
        IsOriented g ∧ PositiveIndegree g ∧ StrictSubsetGrowth g := by
  classical
  obtain ⟨n, hn, s, hs, hbad, hminimal, hboundary, hindegree⟩ :=
    exists_minimal_counterexample hr hcounter
  refine ⟨n, hn, blowup s (n + 1), blowup_isOriented hs (n + 1),
    blowup_positiveIndegree hindegree (n + 1), ?_⟩
  apply blowup_strictSubsetGrowth hs hindegree
    (subsetDeficit_of_minimal hs hbad hminimal hboundary)
  simpa only [Fintype.card_fin] using Nat.lt_succ_self n

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.PruningDefinitions
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {V : Type*}

def Conflict (r : V → V → Prop) (a b : V × V) : Prop :=
  r a.1 b.1 ∧ r b.2 a.2

def LeftCovers (r : V → V → Prop) (a z : V × V) : Prop :=
  a.2 = z.2 ∧ r a.1 z.1

def RightCovers (r : V → V → Prop) (b z : V × V) : Prop :=
  b.1 = z.1 ∧ r b.2 z.2

variable [Fintype V] [DecidableEq V]

noncomputable section

def leftImage (r : V → V → Prop) (R : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ p, (p, z.2) ∈ R ∧ r p z.1)

def rightImage (r : V → V → Prop) (C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ s, (z.1, s) ∈ C ∧ r s z.2)

def Covered (r : V → V → Prop) (R C : Finset (V × V)) (z : V × V) : Prop :=
  z ∈ leftImage r R ∨ z ∈ rightImage r C

def Z (r : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z =>
    ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r p z.1 ∧ r s z.2)

def H (r : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun h =>
    ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r h.1 i ∧ r h.2 j)

def ConflictFree (r : V → V → Prop) (R C : Finset (V × V)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ C, ¬ Conflict r a b

def uncoveredZ (r : V → V → Prop) (R C R' C' : Finset (V × V)) :
    Finset (V × V) := by
  classical
  exact (Z r R C).filter (fun z => ¬ Covered r R' C' z)

structure PruningResult (r : V → V → Prop) (R C R' C' : Finset (V × V)) : Prop where
  subset_left : R' ⊆ R
  subset_right : C' ⊆ C
  no_conflicts : ConflictFree r R' C'
  retain_left : ∀ a ∈ R, (∀ b ∈ C, ¬ Conflict r a b) → a ∈ R'
  retain_right : ∀ b ∈ C, (∀ a ∈ R, ¬ Conflict r a b) → b ∈ C'
  deletion_bound : (R \ R').card + (C \ C').card ≤
    (H r R C).card + (uncoveredZ r R C R' C').card

def PruningStatement (r : V → V → Prop) : Prop :=
  ∀ R C : Finset (V × V), ∃ R' C', PruningResult r R C R' C'

@[simp] theorem mem_leftImage {r : V → V → Prop} {R : Finset (V × V)}
    {z : V × V} : z ∈ leftImage r R ↔ ∃ p, (p, z.2) ∈ R ∧ r p z.1 := by
  classical
  simp [leftImage]

@[simp] theorem mem_rightImage {r : V → V → Prop} {C : Finset (V × V)}
    {z : V × V} : z ∈ rightImage r C ↔ ∃ s, (z.1, s) ∈ C ∧ r s z.2 := by
  classical
  simp [rightImage]

@[simp] theorem mem_Z {r : V → V → Prop} {R C : Finset (V × V)} {z : V × V} :
    z ∈ Z r R C ↔
      ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r p z.1 ∧ r s z.2 := by
  classical
  simp [Z]

@[simp] theorem mem_H {r : V → V → Prop} {R C : Finset (V × V)} {h : V × V} :
    h ∈ H r R C ↔
      ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r h.1 i ∧ r h.2 j := by
  classical
  simp [H]

@[simp] theorem mem_uncoveredZ {r : V → V → Prop}
    {R C R' C' : Finset (V × V)} {z : V × V} :
    z ∈ uncoveredZ r R C R' C' ↔ z ∈ Z r R C ∧ ¬ Covered r R' C' z := by
  classical
  simp only [uncoveredZ, Finset.mem_filter]

theorem exists_leftCovers_iff {r : V → V → Prop} {R : Finset (V × V)}
    {z : V × V} : (∃ a ∈ R, LeftCovers r a z) ↔ z ∈ leftImage r R := by
  constructor
  · rintro ⟨⟨p, j⟩, ha, hj, hpi⟩
    apply mem_leftImage.mpr
    refine ⟨p, ?_, hpi⟩
    change j = z.2 at hj
    simpa only [hj] using ha
  · intro hz
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hz
    exact ⟨(p, z.2), hp, rfl, hpi⟩

theorem exists_rightCovers_iff {r : V → V → Prop} {C : Finset (V × V)}
    {z : V × V} : (∃ b ∈ C, RightCovers r b z) ↔ z ∈ rightImage r C := by
  constructor
  · rintro ⟨⟨i, s⟩, hb, hi, hsj⟩
    apply mem_rightImage.mpr
    refine ⟨s, ?_, hsj⟩
    change i = z.1 at hi
    simpa only [hi] using hb
  · intro hz
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hz
    exact ⟨(z.1, s), hs, rfl, hsj⟩

@[simp] theorem leftImage_empty (r : V → V → Prop) : leftImage r ∅ = ∅ := by
  classical
  ext z
  simp

@[simp] theorem rightImage_empty (r : V → V → Prop) : rightImage r ∅ = ∅ := by
  classical
  ext z
  simp

theorem leftImage_mono (r : V → V → Prop) {R R' : Finset (V × V)}
    (h : R ⊆ R') : leftImage r R ⊆ leftImage r R' := by
  intro z hz
  obtain ⟨p, hp, hpz⟩ := mem_leftImage.mp hz
  exact mem_leftImage.mpr ⟨p, h hp, hpz⟩

theorem rightImage_mono (r : V → V → Prop) {C C' : Finset (V × V)}
    (h : C ⊆ C') : rightImage r C ⊆ rightImage r C' := by
  intro z hz
  obtain ⟨s, hs, hsz⟩ := mem_rightImage.mp hz
  exact mem_rightImage.mpr ⟨s, h hs, hsz⟩

theorem Covered.mono {r : V → V → Prop} {R C R' C' : Finset (V × V)}
    (hR : R ⊆ R') (hC : C ⊆ C') {z : V × V}
    (h : Covered r R C z) : Covered r R' C' z := by
  rcases h with h | h
  · exact Or.inl (leftImage_mono r hR h)
  · exact Or.inr (rightImage_mono r hC h)

theorem Z_eq_inter (r : V → V → Prop) (R C : Finset (V × V)) :
    Z r R C = leftImage r R ∩ rightImage r C := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨p, s, hp, hs, hpi, hsj⟩ := mem_Z.mp hz
    exact Finset.mem_inter.mpr
      ⟨mem_leftImage.mpr ⟨p, hp, hpi⟩, mem_rightImage.mpr ⟨s, hs, hsj⟩⟩
  · intro hz
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hz
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hl
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hr
    exact mem_Z.mpr ⟨p, s, hp, hs, hpi, hsj⟩

theorem conflict_corner_mem_Z {r : V → V → Prop} {R C : Finset (V × V)}
    {a b : V × V} (ha : a ∈ R) (hb : b ∈ C) (hc : Conflict r a b) :
    (b.1, a.2) ∈ Z r R C := by
  exact mem_Z.mpr ⟨a.1, b.2, by simpa using ha, by simpa using hb, hc.1, hc.2⟩

theorem conflict_corner_mem_H {r : V → V → Prop} {R C : Finset (V × V)}
    {a b : V × V} (ha : a ∈ R) (hb : b ∈ C) (hc : Conflict r a b) :
    (a.1, b.2) ∈ H r R C := by
  exact mem_H.mpr ⟨b.1, a.2, by simpa using ha, by simpa using hb, hc.1, hc.2⟩

theorem conflictFree_iff_disjoint {r : V → V → Prop} {R C : Finset (V × V)} :
    ConflictFree r R C ↔ Disjoint (leftImage r R) (rightImage r C) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro z hl hr
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hl
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hr
    exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩
  · intro h a ha b hb hc
    have hl : (b.1, a.2) ∈ leftImage r R :=
      mem_leftImage.mpr ⟨a.1, by simpa using ha, hc.1⟩
    have hr : (b.1, a.2) ∈ rightImage r C :=
      mem_rightImage.mpr ⟨b.2, by simpa using hb, hc.2⟩
    exact Finset.disjoint_left.mp h hl hr

omit [Fintype V] [DecidableEq V] in
theorem ConflictFree.mono {r : V → V → Prop} {R C R' C' : Finset (V × V)}
    (h : ConflictFree r R C) (hR : R' ⊆ R) (hC : C' ⊆ C) :
    ConflictFree r R' C' := by
  intro a ha b hb
  exact h a (hR ha) b (hC hb)

theorem Z_eq_empty_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : Z r R C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p, s, hp, hs, hpi, hsj⟩ := mem_Z.mp hz
  exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩

theorem H_eq_empty_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : H r R C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨i, j, hp, hs, hpi, hsj⟩ := mem_H.mp hz
  exact h (z.1, j) hp (i, z.2) hs ⟨hpi, hsj⟩

theorem conflictFree_left_not_covers_Z {r : V → V → Prop}
    {R C : Finset (V × V)} {a z : V × V}
    (ha : ∀ b ∈ C, ¬ Conflict r a b) (hz : z ∈ Z r R C) :
    ¬ LeftCovers r a z := by
  intro hc
  obtain ⟨p, s, _, hs, _, hsj⟩ := mem_Z.mp hz
  apply ha (z.1, s) hs
  refine ⟨hc.2, ?_⟩
  simpa only [hc.1] using hsj

theorem conflictFree_right_not_covers_Z {r : V → V → Prop}
    {R C : Finset (V × V)} {b z : V × V}
    (hb : ∀ a ∈ R, ¬ Conflict r a b) (hz : z ∈ Z r R C) :
    ¬ RightCovers r b z := by
  intro hc
  obtain ⟨p, s, hp, _, hpi, _⟩ := mem_Z.mp hz
  apply hb (p, z.2) hp
  refine ⟨?_, hc.2⟩
  simpa only [hc.1] using hpi

theorem uncoveredZ_eq_sdiff (r : V → V → Prop) (R C R' C' : Finset (V × V)) :
    uncoveredZ r R C R' C' = Z r R C \ (leftImage r R' ∪ rightImage r C') := by
  classical
  ext z
  simp only [mem_uncoveredZ, Finset.mem_sdiff, Finset.mem_union, Covered]

theorem pruningResult_self {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : PruningResult r R C R C where
  subset_left := fun _ ha => ha
  subset_right := fun _ hb => hb
  no_conflicts := h
  retain_left := fun _ ha _ => ha
  retain_right := fun _ hb _ => hb
  deletion_bound := by simp

theorem exists_pruning_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : ∃ R' C', PruningResult r R C R' C' :=
  ⟨R, C, pruningResult_self h⟩

end
end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Matching
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*}

def IsMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, E e.1 e.2) ∧
    Set.InjOn Prod.fst (M : Set (L × R)) ∧
    Set.InjOn Prod.snd (M : Set (L × R))

def IsMaximumMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  IsMatching E M ∧ ∀ N, IsMatching E N → N.card ≤ M.card

def IsVertexCover (E : L → R → Prop) (A : Finset L) (B : Finset R) : Prop :=
  ∀ l r, E l r → l ∈ A ∨ r ∈ B

@[simp] theorem isMatching_empty (E : L → R → Prop) :
    IsMatching E ∅ := by
  simp [IsMatching, Set.InjOn]

theorem IsMatching.submatching {E : L → R → Prop} {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  refine ⟨fun e he => hM.1 e (hNM he), ?_, ?_⟩
  · intro e he f hf hef
    exact hM.2.1 (hNM he) (hNM hf) hef
  · intro e he f hf hef
    exact hM.2.2 (hNM he) (hNM hf) hef

theorem IsMatching.mono_relation {E F : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) (hEF : ∀ l r, E l r → F l r) : IsMatching F M :=
  ⟨fun e he => hEF e.1 e.2 (hM.1 e he), hM.2⟩

theorem IsMatching.left_unique {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) {l : L} {r s : R}
    (hr : (l, r) ∈ M) (hs : (l, s) ∈ M) : r = s := by
  exact congrArg Prod.snd (hM.2.1 hr hs rfl)

theorem IsMatching.right_unique {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) {l k : L} {r : R}
    (hl : (l, r) ∈ M) (hk : (k, r) ∈ M) : l = k := by
  exact congrArg Prod.fst (hM.2.2 hl hk rfl)

section DecidableEq

variable [DecidableEq L] [DecidableEq R]

def leftVertices (M : Finset (L × R)) : Finset L := M.image Prod.fst

def rightVertices (M : Finset (L × R)) : Finset R := M.image Prod.snd

omit [DecidableEq R] in
@[simp] theorem mem_leftVertices {M : Finset (L × R)} {l : L} :
    l ∈ leftVertices M ↔ ∃ r, (l, r) ∈ M := by
  simp only [leftVertices, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, r⟩, hkr, hkl⟩
    cases hkl
    exact ⟨r, hkr⟩
  · rintro ⟨r, hr⟩
    exact ⟨(l, r), hr, rfl⟩

omit [DecidableEq L] in
@[simp] theorem mem_rightVertices {M : Finset (L × R)} {r : R} :
    r ∈ rightVertices M ↔ ∃ l, (l, r) ∈ M := by
  simp only [rightVertices, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, s⟩, hls, hsr⟩
    cases hsr
    exact ⟨l, hls⟩
  · rintro ⟨l, hl⟩
    exact ⟨(l, r), hl, rfl⟩

omit [DecidableEq R] in
theorem matching_card_leftVertices {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) : (leftVertices M).card = M.card :=
  Finset.card_image_iff.mpr hM.2.1

omit [DecidableEq L] in
theorem matching_card_rightVertices {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) : (rightVertices M).card = M.card :=
  Finset.card_image_iff.mpr hM.2.2

omit [DecidableEq R] in
theorem matching_card_le_cover_card {E : L → R → Prop}
    {M : Finset (L × R)} {A : Finset L} {B : Finset R}
    (hM : IsMatching E M) (hC : IsVertexCover E A B) :
    M.card ≤ A.card + B.card := by
  classical
  let ML := M.filter fun e => e.1 ∈ A
  let MR := M.filter fun e => e.1 ∉ A
  have hL : ML.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he f hf hef
      exact hM.2.1 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  have hR : MR.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heM, heA⟩
      exact (hC e.1 e.2 (hM.1 e heM)).resolve_left heA
    · intro e he f hf hef
      exact hM.2.2 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  calc
    M.card = ML.card + MR.card :=
      (Finset.card_filter_add_card_filter_not (s := M) (fun e => e.1 ∈ A)).symm
    _ ≤ A.card + B.card := Nat.add_le_add hL hR

end DecidableEq

section Finite

variable [Fintype L] [Fintype R]

theorem exists_maximum_matching (E : L → R → Prop) :
    ∃ M, IsMaximumMatching E M := by
  classical
  let candidates : Finset (Finset (L × R)) := Finset.univ.filter (IsMatching E)
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates]
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM).2, ?_⟩
  intro N hN
  exact hmax N (by simp [candidates, hN])

theorem exists_maximum_matching_min_cost (E : L → R → Prop)
    (cost : Finset (L × R) → ℕ) :
    ∃ M, IsMaximumMatching E M ∧
      ∀ N, IsMatching E N → N.card = M.card → cost M ≤ cost N := by
  classical
  obtain ⟨M₀, hM₀, hmax₀⟩ := exists_maximum_matching E
  let candidates : Finset (Finset (L × R)) :=
    Finset.univ.filter fun N => IsMatching E N ∧ N.card = M₀.card
  have hne : candidates.Nonempty := by
    refine ⟨M₀, ?_⟩
    simp [candidates, hM₀]
  obtain ⟨M, hM, hmin⟩ := candidates.exists_min_image cost hne
  have hM' : IsMatching E M ∧ M.card = M₀.card := (Finset.mem_filter.mp hM).2
  refine ⟨M, ⟨hM'.1, ?_⟩, ?_⟩
  · intro N hN
    rw [hM'.2]
    exact hmax₀ N hN
  · intro N hN hcard
    exact hmin N (by simp [candidates, hN, hcard, hM'.2])

end Finite

end SeymourSecondNeighborhood.Bipartite

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.AugmentedGraph
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev LeftVertex (r : V → V → Prop) (R C : Finset (V × V)) :=
  ↥R ⊕ ↥(Z r R C)

abbrev RightVertex (r : V → V → Prop) (R C : Finset (V × V)) :=
  ↥C ⊕ ↥(Z r R C)

def AugmentedEdge (r : V → V → Prop) (R C : Finset (V × V)) :
    LeftVertex r R C → RightVertex r R C → Prop
  | Sum.inl a, Sum.inl b => Conflict r a.val b.val
  | Sum.inl a, Sum.inr z => LeftCovers r a.val z.val
  | Sum.inr z, Sum.inl b => RightCovers r b.val z.val
  | Sum.inr _, Sum.inr _ => False

def OriginalRelation (r : V → V → Prop) (R C : Finset (V × V))
    (a : R) (b : C) : Prop := Conflict r a.val b.val

def AlphaRelation (r : V → V → Prop) (R C : Finset (V × V))
    (z : Z r R C) (a : R) : Prop := LeftCovers r a.val z.val

def BetaRelation (r : V → V → Prop) (R C : Finset (V × V))
    (z : Z r R C) (b : C) : Prop := RightCovers r b.val z.val

variable {r : V → V → Prop} {R C : Finset (V × V)}

def originalLift (e : ↥R × ↥C) : LeftVertex r R C × RightVertex r R C :=
  (Sum.inl e.1, Sum.inl e.2)

def alphaLift (e : ↥(Z r R C) × ↥R) :
    LeftVertex r R C × RightVertex r R C :=
  (Sum.inl e.2, Sum.inr e.1)

def betaLift (e : ↥(Z r R C) × ↥C) :
    LeftVertex r R C × RightVertex r R C :=
  (Sum.inr e.1, Sum.inl e.2)

theorem originalLift_injective :
    Function.Injective (originalLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
    (Sum.inl.inj (congrArg Prod.snd h))

theorem alphaLift_injective :
    Function.Injective (alphaLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inr.inj (congrArg Prod.snd h))
    (Sum.inl.inj (congrArg Prod.fst h))

theorem betaLift_injective :
    Function.Injective (betaLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h))
    (Sum.inl.inj (congrArg Prod.snd h))

noncomputable def originalEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) : Finset (↥R × ↥C) := by
  classical
  exact Finset.univ.filter (fun e => originalLift e ∈ M)

noncomputable def alphaEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) :
    Finset (↥(Z r R C) × ↥R) := by
  classical
  exact Finset.univ.filter (fun e => alphaLift e ∈ M)

noncomputable def betaEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) :
    Finset (↥(Z r R C) × ↥C) := by
  classical
  exact Finset.univ.filter (fun e => betaLift e ∈ M)

@[simp] theorem mem_originalEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)} {e : ↥R × ↥C} :
    e ∈ originalEdges M ↔ originalLift e ∈ M := by
  classical
  simp [originalEdges]

@[simp] theorem mem_alphaEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    {e : ↥(Z r R C) × ↥R} : e ∈ alphaEdges M ↔ alphaLift e ∈ M := by
  classical
  simp [alphaEdges]

@[simp] theorem mem_betaEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    {e : ↥(Z r R C) × ↥C} : e ∈ betaEdges M ↔ betaLift e ∈ M := by
  classical
  simp [betaEdges]

theorem originalEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (OriginalRelation r R C) (originalEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (originalLift e) (mem_originalEdges.mp he)
  · intro e he f hf h
    apply originalLift_injective
    exact hM.2.1 (mem_originalEdges.mp he) (mem_originalEdges.mp hf)
      (congrArg Sum.inl h)
  · intro e he f hf h
    apply originalLift_injective
    exact hM.2.2 (mem_originalEdges.mp he) (mem_originalEdges.mp hf)
      (congrArg Sum.inl h)

theorem alphaEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (AlphaRelation r R C) (alphaEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (alphaLift e) (mem_alphaEdges.mp he)
  · intro e he f hf h
    apply alphaLift_injective
    exact hM.2.2 (mem_alphaEdges.mp he) (mem_alphaEdges.mp hf)
      (congrArg Sum.inr h)
  · intro e he f hf h
    apply alphaLift_injective
    exact hM.2.1 (mem_alphaEdges.mp he) (mem_alphaEdges.mp hf)
      (congrArg Sum.inl h)

theorem betaEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (BetaRelation r R C) (betaEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (betaLift e) (mem_betaEdges.mp he)
  · intro e he f hf h
    apply betaLift_injective
    exact hM.2.1 (mem_betaEdges.mp he) (mem_betaEdges.mp hf)
      (congrArg Sum.inr h)
  · intro e he f hf h
    apply betaLift_injective
    exact hM.2.2 (mem_betaEdges.mp he) (mem_betaEdges.mp hf)
      (congrArg Sum.inl h)

theorem original_alpha_left_ne
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    {e : ↥R × ↥C} (he : e ∈ originalEdges M)
    {a : ↥(Z r R C) × ↥R} (ha : a ∈ alphaEdges M) : e.1 ≠ a.2 := by
  intro h
  have heq := hM.2.1 (mem_originalEdges.mp he) (mem_alphaEdges.mp ha)
    (congrArg Sum.inl h)
  have hright := congrArg Prod.snd heq
  cases hright

theorem original_beta_right_ne
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    {e : ↥R × ↥C} (he : e ∈ originalEdges M)
    {b : ↥(Z r R C) × ↥C} (hb : b ∈ betaEdges M) : e.2 ≠ b.2 := by
  intro h
  have heq := hM.2.2 (mem_originalEdges.mp he) (mem_betaEdges.mp hb)
    (congrArg Sum.inl h)
  have hleft := congrArg Prod.fst heq
  cases hleft

theorem alphaEdges_image
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    (alphaEdges M).image alphaLift = M.filter (fun e => e.2.isRight) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨z, a⟩, ha, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨mem_alphaEdges.mp ha, rfl⟩
  · intro he
    obtain ⟨he, hright⟩ := Finset.mem_filter.mp he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a =>
      cases b with
      | inl b => simp at hright
      | inr z => exact Finset.mem_image.mpr ⟨(z, a), mem_alphaEdges.mpr he, rfl⟩
    | inr z =>
      cases b with
      | inl b => simp at hright
      | inr w => exact False.elim (hM.1 _ he)

theorem betaEdges_image
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    (betaEdges M).image betaLift = M.filter (fun e => e.1.isRight) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨z, b⟩, hb, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨mem_betaEdges.mp hb, rfl⟩
  · intro he
    obtain ⟨he, hleft⟩ := Finset.mem_filter.mp he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a => simp at hleft
    | inr z =>
      cases b with
      | inl b => exact Finset.mem_image.mpr ⟨(z, b), mem_betaEdges.mpr he, rfl⟩
      | inr w => exact False.elim (hM.1 _ he)

theorem augmented_matching_eq_three_images
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    M = (originalEdges M).image originalLift ∪
      (alphaEdges M).image alphaLift ∪ (betaEdges M).image betaLift := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a =>
      cases b with
      | inl b =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(a, b), mem_originalEdges.mpr he, rfl⟩))
      | inr z =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, a), mem_alphaEdges.mpr he, rfl⟩))
    | inr z =>
      cases b with
      | inl b =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, b), mem_betaEdges.mpr he, rfl⟩)
      | inr w => exact False.elim (hM.1 _ he)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        exact mem_originalEdges.mp ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        exact mem_alphaEdges.mp ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact mem_betaEdges.mp ha

theorem augmented_matching_card
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    M.card = (originalEdges M).card + (alphaEdges M).card + (betaEdges M).card := by
  classical
  have hOA : Disjoint ((originalEdges M).image originalLift)
      ((alphaEdges M).image alphaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, h⟩ := Finset.mem_image.mp hf
    have hright := congrArg Prod.snd h
    cases hright
  have hOB : Disjoint ((originalEdges M).image originalLift)
      ((betaEdges M).image betaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hf
    have hleft := congrArg Prod.fst h
    cases hleft
  have hAB : Disjoint ((alphaEdges M).image alphaLift)
      ((betaEdges M).image betaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hf
    have hleft := congrArg Prod.fst h
    cases hleft
  calc
    M.card = (((originalEdges M).image originalLift ∪
        (alphaEdges M).image alphaLift) ∪ (betaEdges M).image betaLift).card :=
      congrArg Finset.card (augmented_matching_eq_three_images hM)
    _ = _ := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hOB, hAB⟩),
        Finset.card_union_of_disjoint hOA,
        Finset.card_image_of_injective _ originalLift_injective,
        Finset.card_image_of_injective _ alphaLift_injective,
        Finset.card_image_of_injective _ betaLift_injective]

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatchingExchange
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} {E : L → R → Prop}

private theorem exchange_matching_subset {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun _ he _ hf h => hM.2.1 (hNM he) (hNM hf) h,
    fun _ he _ hf h => hM.2.2 (hNM he) (hNM hf) h⟩

private theorem exchange_matching_insert [DecidableEq L] [DecidableEq R]
    {M : Finset (L × R)} (hM : IsMatching E M) {a : L} {b : R}
    (hab : E a b) (ha : ∀ e ∈ M, e.1 ≠ a) (hb : ∀ e ∈ M, e.2 ≠ b) :
    IsMatching E (insert (a, b) M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hab
    · exact hM.1 e he
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (ha f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (ha e he hef)
      · exact hM.2.1 he hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (hb f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (hb e he hef)
      · exact hM.2.2 he hf hef

theorem exists_matching_saturating_left_of_card_lt [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {M N : Finset (L × R)} (hM : IsMatching E M) (hN : IsMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsMatching E Q ∧ Q.card = N.card ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  let family : Finset (Finset (L × R)) :=
    Finset.univ.filter (fun Q => IsMatching E Q ∧ Q.card = N.card)
  have hNfamily : N ∈ family := by simp [family, hN]
  obtain ⟨Q, hQfamily, hQmax⟩ :=
    family.exists_max_image (fun Q => (Q ∩ M).card) ⟨N, hNfamily⟩
  have hQ : IsMatching E Q ∧ Q.card = N.card :=
    (Finset.mem_filter.mp hQfamily).2
  refine ⟨Q, hQ.1, hQ.2, ?_⟩
  intro a ha
  by_contra haQ
  obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp ha
  have hfree : ∀ e ∈ Q, e.1 ≠ m.1 := by
    intro e he heq
    exact haQ (Finset.mem_image.mpr ⟨e, he, heq⟩)
  have hmQ : m ∉ Q := fun hm => hfree m hm rfl
  have hexternal : ∃ e ∈ Q, e ∉ M := by
    by_contra h
    have hQM : Q ⊆ M := by
      intro e he
      by_contra heM
      exact h ⟨e, he, heM⟩
    have := Finset.card_le_card hQM
    omega
  have hremove : ∃ e ∈ Q, e ∉ M ∧ ∀ f ∈ Q, f.2 = m.2 → f = e := by
    by_cases hright : ∃ e ∈ Q, e.2 = m.2
    · obtain ⟨e, heQ, he⟩ := hright
      have heM : e ∉ M := by
        intro heM
        have hem : e = m := hM.2.2 heM hmM he
        exact hmQ (hem ▸ heQ)
      exact ⟨e, heQ, heM, fun f hf hfm => hQ.1.2.2 hf heQ (hfm.trans he.symm)⟩
    · obtain ⟨e, heQ, heM⟩ := hexternal
      exact ⟨e, heQ, heM, fun f hf hfm => False.elim (hright ⟨f, hf, hfm⟩)⟩
  obtain ⟨e, heQ, heM, he_unique⟩ := hremove
  let Q' := insert m (Q.erase e)
  have hQ'match : IsMatching E Q' := by
    apply exchange_matching_insert
      (exchange_matching_subset hQ.1 (Finset.erase_subset e Q)) (hM.1 m hmM)
    · intro f hf
      exact hfree f (Finset.mem_of_mem_erase hf)
    · intro f hf hfm
      exact (Finset.mem_erase.mp hf).1 (he_unique f (Finset.mem_of_mem_erase hf) hfm)
  have hmQerase : m ∉ Q.erase e := fun hm => hmQ (Finset.mem_of_mem_erase hm)
  have hQ'card : Q'.card = N.card := by
    dsimp [Q']
    rw [Finset.card_insert_of_notMem hmQerase, Finset.card_erase_of_mem heQ]
    have : 0 < Q.card := Finset.card_pos.mpr ⟨e, heQ⟩
    omega
  have hQ'family : Q' ∈ family := by simp [family, hQ'match, hQ'card]
  have hinter : Q' ∩ M = insert m (Q ∩ M) := by
    ext f
    simp only [Q', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hfQ⟩, hfM⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hfQ, hfM⟩
    · rintro (rfl | ⟨hfQ, hfM⟩)
      · exact ⟨Or.inl rfl, hmM⟩
      · exact ⟨Or.inr ⟨fun hfe => heM (hfe ▸ hfM), hfQ⟩, hfM⟩
  have hmInter : m ∉ Q ∩ M := fun hm => hmQ (Finset.mem_inter.mp hm).1
  have hstrict : (Q ∩ M).card < (Q' ∩ M).card := by
    rw [hinter, Finset.card_insert_of_notMem hmInter]
    omega
  exact (not_lt_of_ge (hQmax Q' hQ'family)) hstrict

theorem exists_matching_one_larger_saturating_left [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {M N : Finset (L × R)} (hM : IsMatching E M) (hN : IsMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsMatching E Q ∧ Q.card = M.card + 1 ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  obtain ⟨N', hN'N, hN'card⟩ :=
    Finset.exists_subset_card_eq (show M.card + 1 ≤ N.card by omega)
  obtain ⟨Q, hQ, hQcard, hQM⟩ :=
    exists_matching_saturating_left_of_card_lt hM
      (exchange_matching_subset hN hN'N) (by omega)
  exact ⟨Q, hQ, hQcard.trans hN'card, hQM⟩

end SeymourSecondNeighborhood.Bipartite

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatchingAugmented
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop}

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem augmented_matching_subset {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun _ he _ hf h => hM.2.1 (hNM he) (hNM hf) h,
    fun _ he _ hf h => hM.2.2 (hNM he) (hNM hf) h⟩

theorem isMaximumMatching_rightBlock_of_minimum_crossing
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a)
    {M : Finset (L × R)} (hM : IsMaximumMatching E M)
    (hmin : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card) :
    IsMaximumMatching (fun a b => E a b ∧ Q b)
      (M.filter (fun e => Q e.2)) := by
  classical
  let α := M.filter (fun e => Q e.2)
  let T := M \ α
  have hαM : α ⊆ M := Finset.filter_subset _ _
  have hα : IsMatching (fun a b => E a b ∧ Q b) α := by
    refine ⟨?_, (augmented_matching_subset hM.1 hαM).2⟩
    intro e he
    exact ⟨hM.1.1 e (hαM he), (Finset.mem_filter.mp he).2⟩
  refine ⟨hα, ?_⟩
  intro N hN
  by_contra hlarge
  have hlarge' : α.card < N.card := Nat.lt_of_not_ge hlarge
  obtain ⟨B, hB, hBcard, hBleft⟩ :=
    exists_matching_one_larger_saturating_left hα hN hlarge'
  have hBE : IsMatching E B :=
    ⟨fun e he => (hB.1 e he).1, hB.2⟩
  have hT : IsMatching E T :=
    augmented_matching_subset hM.1 Finset.sdiff_subset
  have hTnotQ : ∀ e ∈ T, ¬Q e.2 := by
    intro e he hQ
    exact (Finset.mem_sdiff.mp he).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hQ⟩)
  let D := T.filter (fun e => e.1 ∈ B.image Prod.fst)
  let U := T \ D
  let M' := U ∪ B
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hUM : U ⊆ M := fun e he =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
  have hDcross : ∀ e ∈ D, P e.1 ∧ ¬Q e.2 := by
    intro e he
    have heT := hDT he
    obtain ⟨b, hbB, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    refine ⟨?_, hTnotQ e heT⟩
    have hbP := hblock b.1 b.2 (hB.1 b hbB).1 (hB.1 b hbB).2
    simpa only [hb] using hbP
  have hDleft : D.image Prod.fst ⊆ B.image Prod.fst \ α.image Prod.fst := by
    intro a ha
    obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp heD).2, ?_⟩
    intro heα
    obtain ⟨f, hfα, hfe⟩ := Finset.mem_image.mp heα
    have heM : e ∈ M := (Finset.mem_sdiff.mp (hDT heD)).1
    have hfe' : f = e := hM.1.2.1 (hαM hfα) heM hfe
    exact (Finset.mem_sdiff.mp (hDT heD)).2 (hfe' ▸ hfα)
  have hDcard : D.card ≤ 1 := by
    have hDinj : Set.InjOn Prod.fst (↑D : Set (L × R)) :=
      fun _ he _ hf h => hT.2.1 (hDT he) (hDT hf) h
    have hc := Finset.card_le_card hDleft
    rw [Finset.card_image_of_injOn hDinj,
      Finset.card_sdiff_of_subset hBleft,
      Finset.card_image_of_injOn hB.2.1,
      Finset.card_image_of_injOn hα.2.1] at hc
    omega
  have hUBleft : ∀ u ∈ U, ∀ b ∈ B, u.1 ≠ b.1 := by
    intro u hu b hb hub
    have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
    have huD : u ∈ D := Finset.mem_filter.mpr
      ⟨huT, Finset.mem_image.mpr ⟨b, hb, hub.symm⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 huD
  have hUBright : ∀ u ∈ U, ∀ b ∈ B, u.2 ≠ b.2 := by
    intro u hu b hb hub
    apply hTnotQ u (Finset.mem_sdiff.mp hu).1
    rw [hub]
    exact (hB.1 b hb).2
  have hU : IsMatching E U := augmented_matching_subset hM.1 hUM
  have hM'match : IsMatching E M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hU.1 e he
      · exact hBE.1 e he
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hU.2.1 he hf hef
        · exact False.elim (hUBleft e he f hf hef)
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact False.elim (hUBleft f hf e he hef.symm)
        · exact hBE.2.1 he hf hef
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hU.2.2 he hf hef
        · exact False.elim (hUBright e he f hf hef)
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact False.elim (hUBright f hf e he hef.symm)
        · exact hBE.2.2 he hf hef
  have hUBdisjoint : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro e heU heB
    exact hUBleft e heU e heB rfl
  have hM'card : M'.card + D.card = M.card + 1 := by
    have hpart := Finset.card_sdiff_add_card_eq_card hαM
    have hpart' := Finset.card_sdiff_add_card_eq_card hDT
    have hunion := Finset.card_union_of_disjoint hUBdisjoint
    change M'.card = U.card + B.card at hunion
    change T.card + α.card = M.card at hpart
    change U.card + D.card = T.card at hpart'
    omega
  have hM'le : M'.card ≤ M.card := hM.2 M' hM'match
  have hDeq : D.card = 1 := by omega
  have hM'eq : M'.card = M.card := by omega
  have hM'max : IsMaximumMatching E M' := by
    refine ⟨hM'match, ?_⟩
    intro N' hN'
    rw [hM'eq]
    exact hM.2 N' hN'
  let C := M.filter (fun e => P e.1 ∧ ¬Q e.2)
  have hDC : D ⊆ C := by
    intro e he
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (hDT he)).1, hDcross e he⟩
  have hcost : M'.filter (fun e => P e.1 ∧ ¬Q e.2) = C \ D := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hPe, hnQe⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_union.mp he with heU | heB
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hUM heU, hPe, hnQe⟩,
            (Finset.mem_sdiff.mp heU).2⟩
      · exact False.elim (hnQe (hB.1 e heB).2)
    · intro he
      obtain ⟨heC, heD⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heM, hPe, hnQe⟩ := Finset.mem_filter.mp heC
      have heT : e ∈ T := Finset.mem_sdiff.mpr
        ⟨heM, fun heα => hnQe (Finset.mem_filter.mp heα).2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨heT, heD⟩)), hPe, hnQe⟩
  have hmin' := hmin M' hM'max
  rw [hcost] at hmin'
  have hpart := Finset.card_sdiff_add_card_eq_card hDC
  change C.card ≤ (C \ D).card at hmin'
  omega

def swapMatching (M : Finset (L × R)) : Finset (R × L) := M.image Prod.swap

omit [Fintype L] [Fintype R] in
@[simp] theorem mem_swapMatching {M : Finset (L × R)} {e : R × L} :
    e ∈ swapMatching M ↔ e.swap ∈ M := by
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    simpa using hf
  · intro he
    exact Finset.mem_image.mpr ⟨e.swap, he, Prod.swap_swap e⟩

omit [Fintype L] [Fintype R] in
@[simp] theorem card_swapMatching (M : Finset (L × R)) :
    (swapMatching M).card = M.card := by
  exact Finset.card_image_of_injective _ Prod.swap_injective

omit [Fintype L] [Fintype R] in
@[simp] theorem swapMatching_swapMatching (M : Finset (L × R)) :
    swapMatching (swapMatching M) = M := by
  ext e
  simp

omit [Fintype L] [Fintype R] in
theorem filter_swapMatching (M : Finset (L × R))
    (p : R × L → Prop) [DecidablePred p] :
    (swapMatching M).filter p = swapMatching (M.filter (fun e => p e.swap)) := by
  ext e
  simp

omit [Fintype L] [Fintype R] in
@[simp] theorem card_filter_swapMatching (M : Finset (L × R))
    (p : R × L → Prop) [DecidablePred p] :
    ((swapMatching M).filter p).card = (M.filter (fun e => p e.swap)).card := by
  rw [filter_swapMatching, card_swapMatching]

omit [Fintype L] [Fintype R] in
theorem IsMatching.swap {M : Finset (L × R)} (hM : IsMatching E M) :
    IsMatching (fun b a => E a b) (swapMatching M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 e.swap (mem_swapMatching.mp he)
  · intro e he f hf hef
    apply Prod.swap_injective
    exact hM.2.2 (mem_swapMatching.mp he) (mem_swapMatching.mp hf) hef
  · intro e he f hf hef
    apply Prod.swap_injective
    exact hM.2.1 (mem_swapMatching.mp he) (mem_swapMatching.mp hf) hef

omit [Fintype L] [Fintype R] in
theorem IsMaximumMatching.swap {M : Finset (L × R)}
    (hM : IsMaximumMatching E M) :
    IsMaximumMatching (fun b a => E a b) (swapMatching M) := by
  refine ⟨hM.1.swap, ?_⟩
  intro N hN
  have hcard := hM.2 (swapMatching N) hN.swap
  simpa using hcard

theorem isMaximumMatching_leftBlock_of_minimum_crossing
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a)
    {M : Finset (L × R)} (hM : IsMaximumMatching E M)
    (hmin : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card) :
    IsMaximumMatching (fun a b => E a b ∧ ¬P a)
      (M.filter (fun e => ¬P e.1)) := by
  classical
  have hblock' : ∀ b a, E a b → ¬P a → ¬Q b := by
    intro b a he hnP hQ
    exact hnP (hblock a b he hQ)
  have hmin' : ∀ N : Finset (R × L),
      IsMaximumMatching (fun b a => E a b) N →
      ((swapMatching M).filter (fun e => ¬Q e.1 ∧ ¬¬P e.2)).card ≤
        (N.filter (fun e => ¬Q e.1 ∧ ¬¬P e.2)).card := by
    intro N hN
    have h := hmin (swapMatching N) hN.swap
    simpa [and_comm] using h
  have hright := isMaximumMatching_rightBlock_of_minimum_crossing
    (fun b => ¬Q b) (fun a => ¬P a) hblock' hM.swap hmin'
  have hleft := hright.swap
  simpa only [filter_swapMatching, swapMatching_swapMatching,
    Prod.snd_swap] using hleft

theorem exists_maximum_matching_with_maximum_blocks
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a) :
    ∃ M : Finset (L × R), IsMaximumMatching E M ∧
      IsMaximumMatching (fun a b => E a b ∧ Q b)
        (M.filter (fun e => Q e.2)) ∧
      IsMaximumMatching (fun a b => E a b ∧ ¬P a)
        (M.filter (fun e => ¬P e.1)) := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_maximum_matching_min_cost E
    (fun N => (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card)
  have hmin' : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card := by
    intro N hN
    exact hmin N hN.1 (Nat.le_antisymm (hM.2 N hN.1) (hN.2 M hM.1))
  exact ⟨M, hM,
    isMaximumMatching_rightBlock_of_minimum_crossing P Q hblock hM hmin',
    isMaximumMatching_leftBlock_of_minimum_crossing P Q hblock hM hmin'⟩

end SeymourSecondNeighborhood.Bipartite

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.AugmentedMatching
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} {R C : Finset (V × V)}

private theorem alphaLift_image_isMatching
    {N : Finset (↥(Z r R C) × ↥R)}
    (hN : IsMatching (AlphaRelation r R C) N) :
    IsMatching (fun a b => AugmentedEdge r R C a b ∧ b.isRight)
      (N.image (alphaLift (r := r) (R := R) (C := C))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hN.1 f hf, by simp [alphaLift]⟩
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg alphaLift (hN.2.2 he' hf' (Sum.inl.inj hef))
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg alphaLift (hN.2.1 he' hf' (Sum.inr.inj hef))

private theorem betaLift_image_isMatching
    {N : Finset (↥(Z r R C) × ↥C)}
    (hN : IsMatching (BetaRelation r R C) N) :
    IsMatching (fun a b => AugmentedEdge r R C a b ∧ ¬a.isLeft)
      (N.image (betaLift (r := r) (R := R) (C := C))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hN.1 f hf, by simp [betaLift]⟩
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg betaLift (hN.2.1 he' hf' (Sum.inr.inj hef))
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg betaLift (hN.2.2 he' hf' (Sum.inl.inj hef))

theorem alphaEdges_isMaximumMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hα : IsMaximumMatching
      (fun a b => AugmentedEdge r R C a b ∧ b.isRight)
      (M.filter (fun e => e.2.isRight))) :
    IsMaximumMatching (AlphaRelation r R C) (alphaEdges M) := by
  classical
  refine ⟨alphaEdges_isMatching hM, ?_⟩
  intro N hN
  have h := hα.2 (N.image alphaLift) (alphaLift_image_isMatching hN)
  rw [Finset.card_image_of_injective _ alphaLift_injective] at h
  have hcard : (M.filter (fun e => e.2.isRight)).card = (alphaEdges M).card := by
    rw [← alphaEdges_image hM, Finset.card_image_of_injective _ alphaLift_injective]
  simpa only [hcard] using h

theorem betaEdges_isMaximumMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hβ : IsMaximumMatching
      (fun a b => AugmentedEdge r R C a b ∧ ¬a.isLeft)
      (M.filter (fun e => ¬e.1.isLeft))) :
    IsMaximumMatching (BetaRelation r R C) (betaEdges M) := by
  classical
  refine ⟨betaEdges_isMatching hM, ?_⟩
  intro N hN
  have h := hβ.2 (N.image betaLift) (betaLift_image_isMatching hN)
  rw [Finset.card_image_of_injective _ betaLift_injective] at h
  have hfilter : M.filter (fun e => ¬e.1.isLeft) =
      M.filter (fun e => e.1.isRight) := by
    ext ⟨a, b⟩
    cases a <;> simp
  have hcard : (M.filter (fun e => ¬e.1.isLeft)).card = (betaEdges M).card := by
    rw [hfilter, ← betaEdges_image hM,
      Finset.card_image_of_injective _ betaLift_injective]
  simpa only [hcard] using h

theorem exists_augmented_maximum_matching (r : V → V → Prop)
    (R C : Finset (V × V)) :
    ∃ M : Finset (LeftVertex r R C × RightVertex r R C),
      IsMaximumMatching (AugmentedEdge r R C) M ∧
      IsMaximumMatching (AlphaRelation r R C) (alphaEdges M) ∧
      IsMaximumMatching (BetaRelation r R C) (betaEdges M) := by
  classical
  have hblock : ∀ a b, AugmentedEdge r R C a b → b.isRight → a.isLeft := by
    intro a b hab hb
    cases a <;> cases b <;> simp_all [AugmentedEdge]
  obtain ⟨M, hM, hα, hβ⟩ := exists_maximum_matching_with_maximum_blocks
    (fun a : LeftVertex r R C => a.isLeft)
    (fun b : RightVertex r R C => b.isRight) hblock
  exact ⟨M, hM, alphaEdges_isMaximumMatching hM.1 hα,
    betaEdges_isMaximumMatching hM.1 hβ⟩

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankMatching
namespace OAI

namespace SeymourSecondNeighborhood

open MvPolynomial

variable {R σ m n κ β : Type*}

noncomputable def supportedVariableMatrix [CommSemiring R]
    (support : m → n → Prop) (label : m → n → σ) :
    Matrix m n (MvPolynomial σ R) := by
  classical
  exact fun i j => if support i j then X (label i j) else 0

theorem supportedVariableMatrix_submatrix [CommSemiring R]
    (support : m → n → Prop) (label : m → n → σ)
    (row : κ → m) (col : κ → n) :
    (supportedVariableMatrix (R := R) support label).submatrix row col =
      supportedVariableMatrix (R := R) (fun i j => support (row i) (col j))
        (fun i j => label (row i) (col j)) := by
  classical
  rfl

theorem exists_eval_supportedVariables_eq_one
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (support : κ → κ → Prop) (label : κ → κ → σ)
    (hdiag : ∀ i, support i i)
    (hlabel : ∀ i j k l, support i j → support k l →
      label i j = label k l → i = k ∧ j = l) :
    ∃ v : σ → R, (MvPolynomial.eval v).mapMatrix
      (supportedVariableMatrix (R := R) support label) = 1 := by
  classical
  let v : σ → R := fun s => if ∃ k, label k k = s then 1 else 0
  refine ⟨v, ?_⟩
  ext i j
  change MvPolynomial.eval v
    (if support i j then X (label i j) else 0) = (1 : Matrix κ κ R) i j
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have hw : ∃ k, label k k = label i i := ⟨i, rfl⟩
    simp [hdiag i, v, hw]
  · by_cases hs : support i j
    · have hw : ¬ ∃ k, label k k = label i j := by
        rintro ⟨k, hk⟩
        obtain ⟨hki, hkj⟩ := hlabel k k i j (hdiag k) hs hk
        exact hij (hki.symm.trans hkj)
      simp [hs, hij, v, hw]
    · simp [hs, hij]

theorem det_supportedVariables_ne_zero
    [Fintype κ] [DecidableEq κ] [CommRing R] [Nontrivial R]
    (support : κ → κ → Prop) (label : κ → κ → σ)
    (hdiag : ∀ i, support i i)
    (hlabel : ∀ i j k l, support i j → support k l →
      label i j = label k l → i = k ∧ j = l) :
    (supportedVariableMatrix (R := R) support label).det ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_eval_supportedVariables_eq_one
    (R := R) support label hdiag hlabel
  intro hzero
  have h := congrArg Matrix.det hv
  rw [Matrix.det_one, ← RingHom.map_det, hzero, map_zero] at h
  exact zero_ne_one h

theorem det_matchingMinor_ne_zero
    [Fintype κ] [DecidableEq κ] [CommRing R] [Nontrivial R]
    (support : m → n → Prop) (label : m → n → σ)
    (row : κ → m) (col : κ → n)
    (hmatched : ∀ i, support (row i) (col i))
    (hlabel : ∀ i j k l, support (row i) (col j) → support (row k) (col l) →
      label (row i) (col j) = label (row k) (col l) → i = k ∧ j = l) :
    ((supportedVariableMatrix (R := R) support label).submatrix row col).det ≠ 0 := by
  rw [supportedVariableMatrix_submatrix]
  exact det_supportedVariables_ne_zero _ _ hmatched hlabel

theorem det_blockSupportedVariables_ne_zero
    [Fintype κ] [DecidableEq κ] [Fintype β] [LinearOrder β]
    [CommRing R] [IsDomain R]
    (support : κ → κ → Prop) (label : κ → κ → σ) (block : κ → β)
    (hdiag : ∀ i, support i i)
    (hblock : ∀ i j, support i j → block i = block j)
    (hlabel : ∀ i j k l, support i j → support k l → block i = block k →
      label i j = label k l → i = k ∧ j = l) :
    (supportedVariableMatrix (R := R) support label).det ≠ 0 := by
  classical
  let M := supportedVariableMatrix (R := R) support label
  have htri : M.BlockTriangular block := by
    intro i j hji
    have hs : ¬ support i j := by
      intro hs
      exact (ne_of_lt hji) (hblock i j hs).symm
    simp [M, supportedVariableMatrix, hs]
  change M.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  change (supportedVariableMatrix (R := R)
    (fun i j : { a // block a = b } => support i.val j.val)
    (fun i j : { a // block a = b } => label i.val j.val)).det ≠ 0
  apply det_supportedVariables_ne_zero
  · intro i
    exact hdiag i.val
  · intro i j k l hij hkl heq
    obtain ⟨hik, hjl⟩ := hlabel i.val j.val k.val l.val hij hkl
      (i.property.trans k.property.symm) heq
    exact ⟨Subtype.ext hik, Subtype.ext hjl⟩

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRank
namespace OAI

namespace SeymourSecondNeighborhood

open scoped BigOperators

section Evaluation

variable {σ ι K : Type*} [CommRing K] [IsDomain K] [Infinite K]

theorem exists_eval_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ a : σ → K, MvPolynomial.eval a p ≠ 0 := by
  classical
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro a
  have ha : MvPolynomial.eval a p = 0 := by
    by_contra ha
    exact h ⟨a, ha⟩
  simpa only [map_zero] using ha

theorem exists_eval_finset_ne_zero (s : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ a : σ → K, ∀ i ∈ s, MvPolynomial.eval a (p i) ≠ 0 := by
  classical
  have hprod : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hprod
  refine ⟨a, ?_⟩
  have heval : (∏ i ∈ s, MvPolynomial.eval a (p i)) ≠ 0 := by
    simpa only [map_prod] using ha
  exact Finset.prod_ne_zero_iff.mp heval

theorem exists_eval_family_ne_zero [Fintype ι] (p : ι → MvPolynomial σ K)
    (hp : ∀ i, p i ≠ 0) :
    ∃ a : σ → K, ∀ i, MvPolynomial.eval a (p i) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_eval_finset_ne_zero Finset.univ p (fun i _ => hp i)
  exact ⟨a, fun i => ha i (Finset.mem_univ i)⟩

end Evaluation

section Matrices

variable {σ K I J : Type*} [CommRing K]

noncomputable def evalPolynomialMatrix (a : σ → K) (M : Matrix I J (MvPolynomial σ K)) :
    Matrix I J K :=
  M.map (MvPolynomial.eval a)

@[simp] theorem evalPolynomialMatrix_apply (a : σ → K)
    (M : Matrix I J (MvPolynomial σ K)) (i : I) (j : J) :
    evalPolynomialMatrix a M i j = MvPolynomial.eval a (M i j) := rfl

@[simp] theorem evalPolynomialMatrix_submatrix {I' J' : Type*} (a : σ → K)
    (M : Matrix I J (MvPolynomial σ K)) (r : I' → I) (c : J' → J) :
    evalPolynomialMatrix a (M.submatrix r c) =
      (evalPolynomialMatrix a M).submatrix r c := rfl

@[simp] theorem det_evalPolynomialMatrix [Fintype I] [DecidableEq I]
    (a : σ → K) (M : Matrix I I (MvPolynomial σ K)) :
    (evalPolynomialMatrix a M).det = MvPolynomial.eval a M.det :=
  ((MvPolynomial.eval a).map_det M).symm

theorem det_ne_zero_of_evalPolynomialMatrix [Fintype I] [DecidableEq I]
    (a : σ → K) (M : Matrix I I (MvPolynomial σ K))
    (h : (evalPolynomialMatrix a M).det ≠ 0) : M.det ≠ 0 := by
  intro hz
  apply h
  simp only [det_evalPolynomialMatrix, hz, map_zero]

end Matrices

section SimultaneousDeterminants

variable {σ κ K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Fintype κ]
variable {I : κ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

theorem exists_simultaneous_det_ne_zero
    (M : ∀ k, Matrix (I k) (I k) (MvPolynomial σ K))
    (hM : ∀ k, (M k).det ≠ 0) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).det ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_eval_family_ne_zero (fun k => (M k).det) hM
  exact ⟨a, fun k => by simpa only [det_evalPolynomialMatrix] using ha k⟩

theorem exists_simultaneous_det_ne_zero_of_witness
    (M : ∀ k, Matrix (I k) (I k) (MvPolynomial σ K))
    (hM : ∀ k, ∃ a : σ → K, (evalPolynomialMatrix a (M k)).det ≠ 0) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).det ≠ 0 := by
  apply exists_simultaneous_det_ne_zero M
  intro k
  obtain ⟨a, ha⟩ := hM k
  exact det_ne_zero_of_evalPolynomialMatrix a (M k) ha

end SimultaneousDeterminants

section SimultaneousRanks

variable {σ κ K : Type*} [Field K] [Infinite K] [Fintype κ]
variable {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]

omit [(k : κ) → Fintype (I k)] in
theorem exists_simultaneous_rank_ge
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial σ K)) (n : κ → ℕ)
    (r : ∀ k, Fin (n k) → I k) (c : ∀ k, Fin (n k) → J k)
    (hminor : ∀ k, ((M k).submatrix (r k) (c k)).det ≠ 0) :
    ∃ a : σ → K, ∀ k, n k ≤ (evalPolynomialMatrix a (M k)).rank := by
  classical
  obtain ⟨a, ha⟩ := exists_simultaneous_det_ne_zero
    (fun k => (M k).submatrix (r k) (c k)) hminor
  refine ⟨a, fun k => ?_⟩
  have hdet : ((evalPolynomialMatrix a (M k)).submatrix (r k) (c k)).det ≠ 0 := by
    simpa only [evalPolynomialMatrix_submatrix] using ha k
  calc
    n k = ((evalPolynomialMatrix a (M k)).submatrix (r k) (c k)).rank := by
      simpa only [Fintype.card_fin] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (evalPolynomialMatrix a (M k)).rank :=
      Matrix.rank_submatrix_le _ (r k) (c k)

omit [(k : κ) → Fintype (I k)] in
theorem exists_simultaneous_rank_eq
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial σ K)) (n : κ → ℕ)
    (r : ∀ k, Fin (n k) → I k) (c : ∀ k, Fin (n k) → J k)
    (hminor : ∀ k, ((M k).submatrix (r k) (c k)).det ≠ 0)
    (hupper : ∀ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).rank ≤ n k) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).rank = n k := by
  obtain ⟨a, ha⟩ := exists_simultaneous_rank_ge M n r c hminor
  exact ⟨a, fun k => le_antisymm (hupper a k) (ha k)⟩

end SimultaneousRanks

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankSupport
namespace OAI

namespace SeymourSecondNeighborhood

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

omit [Fintype I] in
private theorem matrix_rank_add_le (B C : Matrix I J K) :
    (B + C).rank ≤ B.rank + C.rank := by
  have hadd : (B + C).mulVecLin = B.mulVecLin + C.mulVecLin :=
    LinearMap.ext fun x => Matrix.add_mulVec B C x
  change Module.finrank K (LinearMap.range (B + C).mulVecLin) ≤
    Module.finrank K (LinearMap.range B.mulVecLin) +
      Module.finrank K (LinearMap.range C.mulVecLin)
  rw [hadd]
  exact (Submodule.finrank_mono
    (LinearMap.range_add_le B.mulVecLin C.mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_le_vertexCover_card (A : Matrix I J K) (s : Finset I) (t : Finset J)
    (hcover : ∀ i j, A i j ≠ 0 → i ∈ s ∨ j ∈ t) :
    A.rank ≤ s.card + t.card := by
  classical
  let B : Matrix I J K := fun i j => if i ∈ s then A i j else 0
  let C : Matrix I J K := fun i j => if i ∈ s then 0 else A i j
  have hsum : A = B + C := by
    ext i j
    change A i j = B i j + C i j
    by_cases hi : i ∈ s <;> simp [B, C, hi]
  have hB : B.rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset B s
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ s at hi
    funext j
    change (if i ∈ s then A i j else 0) = 0
    simp [hi]
  have hC : C.transpose.rank ≤ t.card := by
    apply Matrix.rank_le_card_of_support_subset C.transpose t
    rw [Function.support_subset_iff']
    intro j hj
    change j ∉ t at hj
    funext i
    change (if i ∈ s then 0 else A i j) = 0
    by_cases hi : i ∈ s
    · simp [hi]
    · have hA : A i j = 0 := by
        by_contra h
        exact (hcover i j h).elim hi hj
      simp [hi, hA]
  calc
    A.rank = (B + C).rank := congrArg Matrix.rank hsum
    _ ≤ B.rank + C.rank := matrix_rank_add_le B C
    _ ≤ s.card + t.card := add_le_add hB (by simpa only [Matrix.rank_transpose] using hC)

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatchingCover
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable {E : L → R → Prop}

omit [DecidableEq L] [DecidableEq R] in
private theorem exists_minimum_vertexCover (E : L → R → Prop) :
    ∃ A : Finset L, ∃ B : Finset R, IsVertexCover E A B ∧
      ∀ A' B', IsVertexCover E A' B' → A.card + B.card ≤ A'.card + B'.card := by
  classical
  let covers : Finset (Finset L × Finset R) :=
    Finset.univ.filter (fun p => IsVertexCover E p.1 p.2)
  have hnonempty : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun l _ _ => Or.inl (Finset.mem_univ l)⟩
  obtain ⟨p, hp, hleast⟩ :=
    covers.exists_min_image (fun p => p.1.card + p.2.card) hnonempty
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  intro A' B' hC
  exact hleast (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)

private theorem minimum_cover_left_hall {A : Finset L} {B : Finset R}
    (hC : IsVertexCover E A B)
    (hmin : ∀ A' B', IsVertexCover E A' B' →
      A.card + B.card ≤ A'.card + B'.card) :
    ∃ f : A → R, Function.Injective f ∧ ∀ a : A, E (a : L) (f a) ∧ f a ∉ B := by
  classical
  let t : A → Finset R := fun a => Finset.univ.filter (fun r => E a r ∧ r ∉ B)
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset L := s.image (fun a : A => (a : L))
    let T : Finset R := s.biUnion t
    have hSA : S ⊆ A := by
      intro l hl
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
      exact a.property
    have hScard : S.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hdisjoint : Disjoint B T := by
      apply Finset.disjoint_left.mpr
      intro r hrB hrT
      obtain ⟨a, _, hra⟩ := Finset.mem_biUnion.mp hrT
      exact (Finset.mem_filter.mp hra).2.2 hrB
    have hreplace : IsVertexCover E (A \ S) (B ∪ T) := by
      intro l r hlr
      by_cases hlS : l ∈ S
      · by_cases hrB : r ∈ B
        · exact Or.inr (Finset.mem_union_left _ hrB)
        · right
          apply Finset.mem_union_right
          obtain ⟨a, has, hal⟩ := Finset.mem_image.mp hlS
          apply Finset.mem_biUnion.mpr
          refine ⟨a, has, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hrB⟩⟩
          rw [hal]
          exact hlr
      · rcases hC l r hlr with hlA | hrB
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlA, hlS⟩)
        · exact Or.inr (Finset.mem_union_left _ hrB)
    have hbound := hmin (A \ S) (B ∪ T) hreplace
    rw [Finset.card_union_of_disjoint hdisjoint] at hbound
    have hsplit := Finset.card_sdiff_add_card_eq_card hSA
    rw [hScard] at hsplit
    change s.card ≤ T.card
    omega
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨f, hfinj, fun a => (Finset.mem_filter.mp (hf a)).2⟩

private theorem minimum_cover_has_equal_matching {A : Finset L} {B : Finset R}
    (hC : IsVertexCover E A B)
    (hmin : ∀ A' B', IsVertexCover E A' B' →
      A.card + B.card ≤ A'.card + B'.card) :
    ∃ N : Finset (L × R), IsMatching E N ∧ N.card = A.card + B.card := by
  classical
  obtain ⟨f, hfinj, hf⟩ := minimum_cover_left_hall hC hmin
  have hCsym : IsVertexCover (fun r l => E l r) B A := by
    intro r l hlr
    exact (hC l r hlr).symm
  have hminsym : ∀ B' A', IsVertexCover (fun r l => E l r) B' A' →
      B.card + A.card ≤ B'.card + A'.card := by
    intro B' A' hC'
    have h := hmin A' B' (fun l r hlr => (hC' r l hlr).symm)
    omega
  obtain ⟨g, hginj, hg⟩ := minimum_cover_left_hall hCsym hminsym
  let P : Finset (L × R) := Finset.univ.image (fun a : A => ((a : L), f a))
  let Q : Finset (L × R) := Finset.univ.image (fun b : B => (g b, (b : R)))
  have hP : IsMatching E P := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact (hf a).1
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      have haa : a = a' := Subtype.ext heq
      subst a'
      rfl
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      have haa : a = a' := hfinj heq
      subst a'
      rfl
  have hQ : IsMatching E Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      exact (hg b).1
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      have hbb : b = b' := hginj heq
      subst b'
      rfl
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      have hbb : b = b' := Subtype.ext heq
      subst b'
      rfl
  have hcrossL : ∀ e ∈ P, ∀ e' ∈ Q, e.1 ≠ e'.1 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change (a : L) = g b at heq
    apply (hg b).2
    rw [← heq]
    exact a.property
  have hcrossR : ∀ e ∈ P, ∀ e' ∈ Q, e.2 ≠ e'.2 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change f a = (b : R) at heq
    apply (hf a).2
    rw [heq]
    exact b.property
  have hmatch : IsMatching E (P ∪ Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hP.1 e he
      · exact hQ.1 e he
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.1 he he' heq
      · exact False.elim (hcrossL e he e' he' heq)
      · exact False.elim (hcrossL e' he' e he heq.symm)
      · exact hQ.2.1 he he' heq
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.2 he he' heq
      · exact False.elim (hcrossR e he e' he' heq)
      · exact False.elim (hcrossR e' he' e he heq.symm)
      · exact hQ.2.2 he he' heq
  have hdisjoint : Disjoint P Q :=
    Finset.disjoint_left.mpr (fun e he he' => hcrossL e he e he' rfl)
  have hPinj : Function.Injective (fun a : A => ((a : L), f a)) := by
    intro a a' h
    exact Subtype.ext (congrArg Prod.fst h)
  have hQinj : Function.Injective (fun b : B => (g b, (b : R))) := by
    intro b b' h
    exact Subtype.ext (congrArg Prod.snd h)
  have hPcard : P.card = A.card := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ hPinj]
    simp
  have hQcard : Q.card = B.card := by
    dsimp [Q]
    rw [Finset.card_image_of_injective _ hQinj]
    simp
  exact ⟨P ∪ Q, hmatch, by rw [Finset.card_union_of_disjoint hdisjoint, hPcard, hQcard]⟩

theorem exists_vertexCover_card_eq_of_isMaximumMatching {M : Finset (L × R)}
    (hM : IsMaximumMatching E M) :
    ∃ A : Finset L, ∃ B : Finset R,
      IsVertexCover E A B ∧ A.card + B.card = M.card ∧
      (∀ l ∈ A, ∃ r, E l r) ∧ (∀ r ∈ B, ∃ l, E l r) := by
  classical
  obtain ⟨A, B, hC, hmin⟩ := exists_minimum_vertexCover E
  obtain ⟨N, hN, hNcard⟩ := minimum_cover_has_equal_matching hC hmin
  have hupper : A.card + B.card ≤ M.card := by
    rw [← hNcard]
    exact hM.2 N hN
  have hcard : A.card + B.card = M.card :=
    Nat.le_antisymm hupper (matching_card_le_cover_card hM.1 hC)
  refine ⟨A, B, hC, hcard, ?_, ?_⟩
  · intro l hl
    by_contra h
    have hreplace : IsVertexCover E (A.erase l) B := by
      intro x r hxr
      rcases hC x r hxr with hx | hr
      · left
        refine Finset.mem_erase.mpr ⟨?_, hx⟩
        intro hxl
        subst x
        exact h ⟨r, hxr⟩
      · exact Or.inr hr
    have hbound := hmin (A.erase l) B hreplace
    have herase := Finset.card_erase_add_one hl
    omega
  · intro r hr
    by_contra h
    have hreplace : IsVertexCover E A (B.erase r) := by
      intro l y hly
      rcases hC l y hly with hl | hy
      · exact Or.inl hl
      · right
        refine Finset.mem_erase.mpr ⟨?_, hy⟩
        intro hyr
        subst y
        exact h ⟨l, hly⟩
    have hbound := hmin A (B.erase r) hreplace
    have herase := Finset.card_erase_add_one hr
    omega

end SeymourSecondNeighborhood.Bipartite

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankFamily
namespace OAI

namespace SeymourSecondNeighborhood

open Bipartite

theorem rank_le_card_of_maximum_matching
    {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {support : I → J → Prop} {matching : Finset (I × J)}
    (hmatching : IsMaximumMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0) : D.rank ≤ matching.card := by
  classical
  obtain ⟨rows, cols, hcover, hcard, _, _⟩ :=
    exists_vertexCover_card_eq_of_isMaximumMatching hmatching
  rw [← hcard]
  apply rank_le_vertexCover_card
  intro i j hij
  apply hcover i j
  by_contra hs
  exact hij (hD i j hs)

theorem rank_eq_card_of_maximum_matching_minor
    {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {support : I → J → Prop} {matching : Finset (I × J)}
    [DecidableEq ↥matching]
    (hmatching : IsMaximumMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0)
    (hdet : (D.submatrix (fun e : ↥matching => e.1.1)
      (fun e : ↥matching => e.1.2)).det ≠ 0) : D.rank = matching.card := by
  apply le_antisymm (rank_le_card_of_maximum_matching hmatching D hD)
  calc
    matching.card = (D.submatrix (fun e : ↥matching => e.1.1)
        (fun e : ↥matching => e.1.2)).rank := by
      simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ D.rank := Matrix.rank_submatrix_le _ _ _

variable {σ κ τ K : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype τ]
variable {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]

theorem exists_eval_maximal_support_rank
    (support : ∀ k, I k → J k → Prop) (label : ∀ k, I k → J k → σ)
    (hlabel : ∀ k i j i' j', support k i j → support k i' j' →
      label k i j = label k i' j' → i = i' ∧ j = j')
    (extra : τ → MvPolynomial σ K) (hextra : ∀ t, extra t ≠ 0) :
    ∃ a : σ → K, (∀ t, MvPolynomial.eval a (extra t) ≠ 0) ∧
      ∀ k (D : Matrix (I k) (J k) K),
        (∀ i j, ¬ support k i j → D i j = 0) →
        D.rank ≤ (evalPolynomialMatrix a
          (supportedVariableMatrix (R := K) (support k) (label k))).rank := by
  classical
  choose matching hmatching using fun k => exists_maximum_matching (support k)
  let row (k : κ) : ↥(matching k) → I k := fun e => e.1.1
  let col (k : κ) : ↥(matching k) → J k := fun e => e.1.2
  let matrix (k : κ) := supportedVariableMatrix (R := K) (support k) (label k)
  let minor (k : κ) := (matrix k).submatrix (row k) (col k)
  have hminor : ∀ k, (minor k).det ≠ 0 := by
    intro k
    apply det_matchingMinor_ne_zero
    · intro e
      exact (hmatching k).1.1 e.1 e.2
    · intro e f g h hef hgh heq
      obtain ⟨heg, hfh⟩ := hlabel k _ _ _ _ hef hgh heq
      exact ⟨Subtype.ext ((hmatching k).1.2.1 e.2 g.2 heg),
        Subtype.ext ((hmatching k).1.2.2 f.2 h.2 hfh)⟩
  let polynomials : Sum κ τ → MvPolynomial σ K :=
    Sum.elim (fun k => (minor k).det) extra
  have hpolynomials : ∀ t, polynomials t ≠ 0 := by
    intro t
    cases t with
    | inl k => exact hminor k
    | inr t => exact hextra t
  obtain ⟨a, ha⟩ := exists_eval_family_ne_zero polynomials hpolynomials
  refine ⟨a, fun t => ha (Sum.inr t), ?_⟩
  intro k D hD
  have hupper : D.rank ≤ (matching k).card :=
    rank_le_card_of_maximum_matching (hmatching k) D hD
  have hdet : ((evalPolynomialMatrix a (matrix k)).submatrix (row k) (col k)).det
      ≠ 0 := by
    rw [← evalPolynomialMatrix_submatrix, det_evalPolynomialMatrix]
    exact ha (Sum.inl k)
  have hlower : (matching k).card ≤ (evalPolynomialMatrix a (matrix k)).rank := by
    calc
      (matching k).card =
          ((evalPolynomialMatrix a (matrix k)).submatrix (row k) (col k)).rank := by
        simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (evalPolynomialMatrix a (matrix k)).rank :=
        Matrix.rank_submatrix_le _ (row k) (col k)
  exact hupper.trans hlower

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatrixMaps
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {V : Type*}

def SupportedCoefficients (r : V → V → Prop) (a : V → V → ℝ) : Prop :=
  ∀ x y, ¬ r x y → a x y = 0

theorem SupportedCoefficients.of_ne_zero {r : V → V → Prop}
    {a : V → V → ℝ} (ha : SupportedCoefficients r a) {x y : V}
    (hxy : a x y ≠ 0) : r x y := by
  by_contra h
  exact hxy (ha x y h)

variable [Fintype V] [DecidableEq V]

noncomputable section

def matrixL (r : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥(Z r R C) ↥R ℝ :=
  Matrix.of fun z left => if z.val.2 = left.val.2 then a left.val.1 z.val.1 else 0

def matrixN (r : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥C ↥(Z r R C) ℝ :=
  Matrix.of fun right z => if right.val.1 = z.val.1 then b right.val.2 z.val.2 else 0

def matrixB (r : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥(H r R C) ↥R ℝ :=
  Matrix.of fun h left => if h.val.1 = left.val.1 then b h.val.2 left.val.2 else 0

def matrixA (r : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥C ↥(H r R C) ℝ :=
  Matrix.of fun right h => if right.val.2 = h.val.2 then a h.val.1 right.val.1 else 0

@[simp] theorem matrixL_apply (r : V → V → Prop) (R C : Finset (V × V))
    (a : V → V → ℝ) (z : ↥(Z r R C)) (left : ↥R) :
    matrixL r R C a z left =
      if z.val.2 = left.val.2 then a left.val.1 z.val.1 else 0 := rfl

@[simp] theorem matrixN_apply (r : V → V → Prop) (R C : Finset (V × V))
    (b : V → V → ℝ) (right : ↥C) (z : ↥(Z r R C)) :
    matrixN r R C b right z =
      if right.val.1 = z.val.1 then b right.val.2 z.val.2 else 0 := rfl

@[simp] theorem matrixB_apply (r : V → V → Prop) (R C : Finset (V × V))
    (b : V → V → ℝ) (h : ↥(H r R C)) (left : ↥R) :
    matrixB r R C b h left =
      if h.val.1 = left.val.1 then b h.val.2 left.val.2 else 0 := rfl

@[simp] theorem matrixA_apply (r : V → V → Prop) (R C : Finset (V × V))
    (a : V → V → ℝ) (right : ↥C) (h : ↥(H r R C)) :
    matrixA r R C a right h =
      if right.val.2 = h.val.2 then a h.val.1 right.val.1 else 0 := rfl

end
end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.KernelRestriction
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev PairFiber (P : Finset (X × X)) (p : X) := {j : X // (p, j) ∈ P}

def fiberIndex (P : Finset (X × X)) (p : X) (j : PairFiber P p) : ↥P :=
  ⟨(p, j.1), j.2⟩

omit [Fintype X] [DecidableEq X] in
theorem fiberIndex_injective (P : Finset (X × X)) (p : X) :
    Function.Injective (fiberIndex P p) := by
  intro j k h
  apply Subtype.ext
  exact congrArg (fun q : ↥P => q.1.2) h

omit [Fintype X] [DecidableEq X] in
theorem mem_range_fiberIndex (P : Finset (X × X)) (p : X) (q : ↥P) :
    q ∈ Set.range (fiberIndex P p) ↔ q.1.1 = p := by
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · rcases q with ⟨⟨q₁, q₂⟩, hq⟩
    intro h
    change q₁ = p at h
    subst q₁
    exact ⟨⟨q₂, hq⟩, rfl⟩

def restrictFiber (P : Finset (X × X)) (p : X) (u : ↥P → ℝ) :
    PairFiber P p → ℝ :=
  fun j => u (fiberIndex P p j)

def matrixD (R C : Finset (X × X)) (b : X → X → ℝ) (p i : X) :
    Matrix (PairFiber C i) (PairFiber R p) ℝ :=
  fun s j => b s.1 j.1

def localSupport (r : X → X → Prop) (R C : Finset (X × X)) (p i : X) :
    Set (PairFiber C i × PairFiber R p) :=
  {q | r q.1.1 q.2.1}

theorem matrixB_mulVec_fiber (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (u : ↥R → ℝ) (p s : X)
    (hps : (p, s) ∈ H r R C) :
    (matrixB r R C b *ᵥ u) ⟨(p, s), hps⟩ =
      ∑ j : PairFiber R p, b s j.1 * u (fiberIndex R p j) := by
  classical
  change (∑ q : ↥R, matrixB r R C b ⟨(p, s), hps⟩ q * u q) = _
  symm
  apply Fintype.sum_of_injective (fiberIndex R p) (fiberIndex_injective R p)
  · intro q hq
    have hfirst : p ≠ q.1.1 := by
      intro heq
      exact hq ((mem_range_fiberIndex R p q).mpr heq.symm)
    simp [matrixB, hfirst]
  · intro j
    simp [matrixB, fiberIndex]

theorem matrixN_transpose_mulVec_fiber (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (v : ↥C → ℝ) (i j : X)
    (hij : (i, j) ∈ Z r R C) :
    ((matrixN r R C b)ᵀ *ᵥ v) ⟨(i, j), hij⟩ =
      ∑ s : PairFiber C i, b s.1 j * v (fiberIndex C i s) := by
  classical
  change (∑ q : ↥C, matrixN r R C b q ⟨(i, j), hij⟩ * v q) = _
  symm
  apply Fintype.sum_of_injective (fiberIndex C i) (fiberIndex_injective C i)
  · intro q hq
    have hfirst : q.1.1 ≠ i := by
      intro heq
      exact hq ((mem_range_fiberIndex C i q).mpr heq)
    simp [matrixN, hfirst]
  · intro s
    simp [matrixN, fiberIndex]

theorem restrictFiber_mem_kernelD (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (hb : SupportedCoefficients r b) (p i : X)
    (hpi : r p i) (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0) :
    matrixD R C b p i *ᵥ restrictFiber R p u = 0 := by
  classical
  funext s
  change (∑ j : PairFiber R p, b s.1 j.1 * u (fiberIndex R p j)) = 0
  by_cases hrow : ∃ j : PairFiber R p, r s.1 j.1
  · obtain ⟨j, hj⟩ := hrow
    have hps : (p, s.1) ∈ H r R C := by
      apply mem_H.mpr
      exact ⟨i, j.1, j.2, s.2, hpi, hj⟩
    rw [← matrixB_mulVec_fiber r R C b u p s.1 hps]
    exact congrFun hu ⟨(p, s.1), hps⟩
  · apply Finset.sum_eq_zero
    intro j _
    have hzero : b s.1 j.1 = 0 := hb s.1 j.1 (fun h => hrow ⟨j, h⟩)
    rw [hzero, zero_mul]

theorem restrictFiber_mem_kernelD_transpose (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (hb : SupportedCoefficients r b)
    (p i : X) (hpi : r p i) (v : ↥C → ℝ)
    (hv : (matrixN r R C b)ᵀ *ᵥ v = 0) :
    (matrixD R C b p i)ᵀ *ᵥ restrictFiber C i v = 0 := by
  classical
  funext j
  change (∑ s : PairFiber C i, b s.1 j.1 * v (fiberIndex C i s)) = 0
  by_cases hcol : ∃ s : PairFiber C i, r s.1 j.1
  · obtain ⟨s, hs⟩ := hcol
    have hij : (i, j.1) ∈ Z r R C := by
      apply mem_Z.mpr
      exact ⟨p, s.1, j.2, s.2, hpi, hs⟩
    rw [← matrixN_transpose_mulVec_fiber r R C b v i j.1 hij]
    exact congrFun hv ⟨(i, j.1), hij⟩
  · apply Finset.sum_eq_zero
    intro s _
    have hzero : b s.1 j.1 = 0 := hb s.1 j.1 (fun h => hcol ⟨s, h⟩)
    rw [hzero, zero_mul]

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MaxSupportKernel
namespace OAI

namespace SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

open Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

def SupportedOn (T : Set (I × J)) (D : Matrix I J ℝ) : Prop :=
  ∀ s j, (s, j) ∉ T → D s j = 0

theorem range_lt_range_add_single [DecidableEq I] [DecidableEq J]
    (D : Matrix I J ℝ) {x : J → ℝ} {y : I → ℝ}
    (hx : D *ᵥ x = 0) (hy : Dᵀ *ᵥ y = 0)
    (s : I) (j : J) (hxj : x j ≠ 0) (hys : y s ≠ 0) :
    LinearMap.range D.mulVecLin <
      LinearMap.range (D + Matrix.single s j (1 : ℝ)).mulVecLin := by
  let E : Matrix I J ℝ := D + Matrix.single s j 1
  let e : I → ℝ := Pi.single s 1
  change LinearMap.range D.mulVecLin < LinearMap.range E.mulVecLin
  have hsingle (w : J → ℝ) :
      Matrix.single s j (1 : ℝ) *ᵥ w = w j • e := by
    ext i
    simp [Matrix.single_mulVec, Function.update_apply, Pi.single_apply, e]
  have hEw (w : J → ℝ) :
      E.mulVecLin w = D.mulVecLin w + w j • e := by
    change (D + Matrix.single s j (1 : ℝ)) *ᵥ w = D *ᵥ w + w j • e
    rw [Matrix.add_mulVec, hsingle]
  have hEx : E.mulVecLin x = x j • e := by
    rw [hEw]
    change D *ᵥ x + x j • e = x j • e
    rw [hx, zero_add]
  have he : e ∈ LinearMap.range E.mulVecLin := by
    have hm : x j • e ∈ LinearMap.range E.mulVecLin := ⟨x, hEx⟩
    have hs := (LinearMap.range E.mulVecLin).smul_mem (x j)⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ hxj, one_smul] using hs
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.range E.mulVecLin := by
    intro z hz
    rcases hz with ⟨w, rfl⟩
    have hm : E.mulVecLin w ∈ LinearMap.range E.mulVecLin := ⟨w, rfl⟩
    have hs := (LinearMap.range E.mulVecLin).sub_mem hm
      ((LinearMap.range E.mulVecLin).smul_mem (w j) he)
    rw [hEw] at hs
    simpa only [add_sub_cancel_right] using hs
  have hnot : e ∉ LinearMap.range D.mulVecLin := by
    rintro ⟨w, hw⟩
    have ha : dotProduct y (D.mulVecLin w) = 0 := by
      change dotProduct y (D *ᵥ w) = 0
      rw [← Matrix.dotProduct_transpose_mulVec D w y, hy, dotProduct_zero]
    rw [hw] at ha
    exact hys (by simpa [e] using ha)
  exact lt_iff_le_not_ge.mpr ⟨hle, fun hge => hnot (hge he)⟩

theorem kernel_support_of_max_rank {T : Set (I × J)} {D : Matrix I J ℝ}
    (hD : SupportedOn T D)
    (hmax : ∀ A : Matrix I J ℝ, SupportedOn T A → A.rank ≤ D.rank)
    {x : J → ℝ} {y : I → ℝ}
    (hx : D *ᵥ x = 0) (hy : Dᵀ *ᵥ y = 0)
    {s : I} {j : J} (hsj : (s, j) ∈ T) :
    x j * y s = 0 := by
  classical
  by_contra hxy
  have hxj : x j ≠ 0 := by
    intro h
    exact hxy (by rw [h, zero_mul])
  have hys : y s ≠ 0 := by
    intro h
    exact hxy (by rw [h, mul_zero])
  have hsupport : SupportedOn T (D + Matrix.single s j (1 : ℝ)) := by
    intro i k hik
    have hne : ¬(s = i ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact hik hsj
    change D i k + Matrix.single s j (1 : ℝ) i k = 0
    rw [hD i k hik, Matrix.single_apply_of_ne s j (1 : ℝ) i k hne, zero_add]
  have hlt : D.rank < (D + Matrix.single s j (1 : ℝ)).rank := by
    change Module.finrank ℝ (LinearMap.range D.mulVecLin) <
      Module.finrank ℝ (LinearMap.range (D + Matrix.single s j (1 : ℝ)).mulVecLin)
    exact Submodule.finrank_lt_finrank_of_lt
      (range_lt_range_add_single D hx hy s j hxj hys)
  exact (not_lt_of_ge (hmax _ hsupport)) hlt

theorem kernel_support {T : Set (I × J)} {D : Matrix I J ℝ}
    (hD : SupportedOn T D)
    (hmax : ∀ A : Matrix I J ℝ, SupportedOn T A → A.rank ≤ D.rank)
    {x : J → ℝ} {y : I → ℝ}
    (hx : x ∈ LinearMap.ker D.mulVecLin)
    (hy : y ∈ LinearMap.ker Dᵀ.mulVecLin)
    {s : I} {j : J} (hsj : (s, j) ∈ T) :
    x j * y s = 0 := by
  exact kernel_support_of_max_rank hD hmax
    (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy) hsj

end SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.KernelConflict
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem matrixD_supported (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (hb : SupportedCoefficients r b) (p i : X) :
    SupportedOn (localSupport r R C p i) (matrixD R C b p i) := by
  intro s j h
  exact hb s.1 j.1 h

def LocalMaximalRanks (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) : Prop :=
  ∀ p i, r p i → ∀ D : Matrix (PairFiber C i) (PairFiber R p) ℝ,
    SupportedOn (localSupport r R C p i) D → D.rank ≤ (matrixD R C b p i).rank

theorem conflict_kernel_product_eq_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0)
    (v : ↥C → ℝ) (hv : (matrixN r R C b)ᵀ *ᵥ v = 0)
    (left : ↥R) (right : ↥C) (hc : Conflict r left.1 right.1) :
    u left * v right = 0 := by
  let j : PairFiber R left.1.1 := ⟨left.1.2, left.2⟩
  let s : PairFiber C right.1.1 := ⟨right.1.2, right.2⟩
  have hx := restrictFiber_mem_kernelD r R C b hb left.1.1 right.1.1 hc.1 u hu
  have hy := restrictFiber_mem_kernelD_transpose r R C b hb
    left.1.1 right.1.1 hc.1 v hv
  have h := kernel_support_of_max_rank
    (matrixD_supported r R C b hb left.1.1 right.1.1)
    (hmax left.1.1 right.1.1 hc.1) hx hy (s := s) (j := j) hc.2
  simpa [restrictFiber, fiberIndex, j, s] using h

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankCoefficients
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X τ : Type*} [Fintype X] [DecidableEq X] [Fintype τ]

abbrev CoefficientVariables (X : Type*) := Sum (X × X) (X × X)

noncomputable def selectedA (r : X → X → Prop)
    (v : CoefficientVariables X → ℝ) (x y : X) : ℝ := by
  classical
  exact if r x y then v (Sum.inl (x, y)) else 0

noncomputable def selectedB (r : X → X → Prop)
    (v : CoefficientVariables X → ℝ) (x y : X) : ℝ := by
  classical
  exact if r x y then v (Sum.inr (x, y)) else 0

omit [Fintype X] [DecidableEq X] in
theorem selectedA_supported (r : X → X → Prop) (v : CoefficientVariables X → ℝ) :
    SupportedCoefficients r (selectedA r v) := by
  classical
  intro x y h
  simp [selectedA, h]

omit [Fintype X] [DecidableEq X] in
theorem selectedB_supported (r : X → X → Prop) (v : CoefficientVariables X → ℝ) :
    SupportedCoefficients r (selectedB r v) := by
  classical
  intro x y h
  simp [selectedB, h]

omit [Fintype X] [DecidableEq X] in
theorem matrixD_eq_eval_supported (r : X → X → Prop) (R C : Finset (X × X))
    (v : CoefficientVariables X → ℝ) (p i : X) :
    matrixD R C (selectedB r v) p i = evalPolynomialMatrix v
      (supportedVariableMatrix (R := ℝ)
        (fun s : PairFiber C i => fun j : PairFiber R p => r s.1 j.1)
        (fun s j => Sum.inr (s.1, j.1))) := by
  classical
  ext s j
  by_cases h : r s.1 j.1 <;>
    simp [matrixD, selectedB, evalPolynomialMatrix, supportedVariableMatrix, h]

theorem exists_coefficients_localMaximalRanks
    (r : X → X → Prop) (R C : Finset (X × X))
    (extra : τ → MvPolynomial (CoefficientVariables X) ℝ)
    (hextra : ∀ t, extra t ≠ 0) :
    ∃ v : CoefficientVariables X → ℝ,
      (∀ t, MvPolynomial.eval v (extra t) ≠ 0) ∧
      SupportedCoefficients r (selectedA r v) ∧
      SupportedCoefficients r (selectedB r v) ∧
      LocalMaximalRanks r R C (selectedB r v) := by
  classical
  let support (q : X × X) (s : PairFiber C q.2) (j : PairFiber R q.1) := r s.1 j.1
  let label (q : X × X) (s : PairFiber C q.2) (j : PairFiber R q.1) :
      CoefficientVariables X := Sum.inr (s.1, j.1)
  have hlabel : ∀ q s j s' j', support q s j → support q s' j' →
      label q s j = label q s' j' → s = s' ∧ j = j' := by
    intro q s j s' j' _ _ h
    have hp : (s.1, j.1) = (s'.1, j'.1) := Sum.inr.inj h
    exact ⟨Subtype.ext (congrArg Prod.fst hp), Subtype.ext (congrArg Prod.snd hp)⟩
  obtain ⟨v, hv, hmax⟩ :=
    exists_eval_maximal_support_rank support label hlabel extra hextra
  refine ⟨v, hv, selectedA_supported r v, selectedB_supported r v, ?_⟩
  intro p i _ D hD
  rw [matrixD_eq_eval_supported]
  apply hmax (p, i) D
  intro s j h
  exact hD s j h

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatrixMapsPolynomial
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Classical Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def matrixLPolynomial (r : X → X → Prop) (R C : Finset (X × X)) :
    Matrix ↥(Z r R C) ↥R (MvPolynomial (CoefficientVariables X) ℝ) :=
  supportedVariableMatrix
    (fun z left => z.1.2 = left.1.2 ∧ r left.1.1 z.1.1)
    (fun z left => Sum.inl (left.1.1, z.1.1))

noncomputable def matrixNPolynomial (r : X → X → Prop) (R C : Finset (X × X)) :
    Matrix ↥C ↥(Z r R C) (MvPolynomial (CoefficientVariables X) ℝ) :=
  supportedVariableMatrix
    (fun right z => right.1.1 = z.1.1 ∧ r right.1.2 z.1.2)
    (fun right z => Sum.inr (right.1.2, z.1.2))

@[simp] theorem matrixLPolynomial_apply (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (left : ↥R) :
    matrixLPolynomial r R C z left =
      if z.1.2 = left.1.2 ∧ r left.1.1 z.1.1
      then MvPolynomial.X (Sum.inl (left.1.1, z.1.1)) else 0 := by
  classical
  by_cases h : z.1.2 = left.1.2 ∧ r left.1.1 z.1.1 <;>
    simp [matrixLPolynomial, supportedVariableMatrix, h]

@[simp] theorem matrixNPolynomial_apply (r : X → X → Prop)
    (R C : Finset (X × X)) (right : ↥C) (z : ↥(Z r R C)) :
    matrixNPolynomial r R C right z =
      if right.1.1 = z.1.1 ∧ r right.1.2 z.1.2
      then MvPolynomial.X (Sum.inr (right.1.2, z.1.2)) else 0 := by
  classical
  by_cases h : right.1.1 = z.1.1 ∧ r right.1.2 z.1.2 <;>
    simp [matrixNPolynomial, supportedVariableMatrix, h]

@[simp] theorem eval_matrixLPolynomial (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixLPolynomial r R C) =
      matrixL r R C (selectedA r v) := by
  classical
  ext z left
  by_cases hcoord : z.1.2 = left.1.2 <;>
    by_cases harrow : r left.1.1 z.1.1 <;>
    simp [evalPolynomialMatrix_apply, matrixLPolynomial_apply, matrixL_apply,
      selectedA, hcoord, harrow]

@[simp] theorem eval_matrixNPolynomial (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNPolynomial r R C) =
      matrixN r R C (selectedB r v) := by
  classical
  ext right z
  by_cases hcoord : right.1.1 = z.1.1 <;>
    by_cases harrow : r right.1.2 z.1.2 <;>
    simp [evalPolynomialMatrix_apply, matrixNPolynomial_apply, matrixN_apply,
      selectedB, hcoord, harrow]

@[simp] theorem eval_matrixNPolynomial_transpose (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNPolynomial r R C)ᵀ =
      (matrixN r R C (selectedB r v))ᵀ := by
  have h := eval_matrixNPolynomial r R C v
  ext z right
  exact congrFun (congrFun h right) z

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankGlobalMinors
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

def matrixLSupport (r : X → X → Prop) (R C : Finset (X × X))
    (z : ↥(Z r R C)) (left : ↥R) : Prop :=
  z.val.2 = left.val.2 ∧ r left.val.1 z.val.1

def matrixNTransposeSupport (r : X → X → Prop) (R C : Finset (X × X))
    (z : ↥(Z r R C)) (right : ↥C) : Prop :=
  right.val.1 = z.val.1 ∧ r right.val.2 z.val.2

@[simp] theorem matrixLSupport_iff_leftCovers (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (left : ↥R) :
    matrixLSupport r R C z left ↔ LeftCovers r left.val z.val := by
  constructor
  · rintro ⟨hcoord, harrow⟩
    exact ⟨hcoord.symm, harrow⟩
  · rintro ⟨hcoord, harrow⟩
    exact ⟨hcoord.symm, harrow⟩

@[simp] theorem matrixNTransposeSupport_iff_rightCovers (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (right : ↥C) :
    matrixNTransposeSupport r R C z right ↔ RightCovers r right.val z.val :=
  Iff.rfl

noncomputable def matrixLMatchingMinor (r : X → X → Prop) (R C : Finset (X × X))
    (M : Finset (↥(Z r R C) × ↥R)) :
    Matrix ↥M ↥M (MvPolynomial (CoefficientVariables X) ℝ) :=
  (matrixLPolynomial r R C).submatrix (fun e : ↥M => e.val.1) (fun e => e.val.2)

noncomputable def matrixNTransposeMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C)) :
    Matrix ↥M ↥M (MvPolynomial (CoefficientVariables X) ℝ) :=
  (matrixNPolynomial r R C)ᵀ.submatrix (fun e : ↥M => e.val.1) (fun e => e.val.2)

@[simp] theorem eval_matrixLMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥R))
    (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixLMatchingMinor r R C M) =
      (matrixL r R C (selectedA r v)).submatrix
        (fun e : ↥M => e.val.1) (fun e => e.val.2) := by
  rw [matrixLMatchingMinor, evalPolynomialMatrix_submatrix, eval_matrixLPolynomial]

@[simp] theorem eval_matrixNTransposeMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C))
    (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNTransposeMatchingMinor r R C M) =
      (matrixN r R C (selectedB r v))ᵀ.submatrix
        (fun e : ↥M => e.val.1) (fun e => e.val.2) := by
  rw [matrixNTransposeMatchingMinor, evalPolynomialMatrix_submatrix,
    eval_matrixNPolynomial_transpose]

theorem det_matrixLMatchingMinor_ne_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥R))
    (hM : Bipartite.IsMatching (matrixLSupport r R C) M) :
    (matrixLMatchingMinor r R C M).det ≠ 0 := by
  classical
  have hdiag : ∀ e : ↥M, matrixLSupport r R C e.val.1 e.val.2 :=
    fun e => hM.1 e.val e.property
  change (supportedVariableMatrix (R := ℝ)
    (fun e f : ↥M => matrixLSupport r R C e.val.1 f.val.2)
    (fun e f : ↥M =>
      (Sum.inl (f.val.2.val.1, e.val.1.val.1) : CoefficientVariables X))).det ≠ 0
  apply det_blockSupportedVariables_ne_zero _ _
    (fun e : ↥M => (Fintype.equivFin X) e.val.1.val.2)
  · exact hdiag
  · intro i j hij
    exact congrArg (Fintype.equivFin X) (hij.1.trans (hdiag j).1.symm)
  · intro i j k l hij hkl hblock hlabel
    have hsecond : i.val.1.val.2 = k.val.1.val.2 :=
      (Fintype.equivFin X).injective hblock
    have hp : (j.val.2.val.1, i.val.1.val.1) =
        (l.val.2.val.1, k.val.1.val.1) := Sum.inl.inj hlabel
    have hlabelFirst := congrArg (fun p : X × X => p.1) hp
    have hlabelSecond := congrArg (fun p : X × X => p.2) hp
    have hrow : i.val.1 = k.val.1 :=
      Subtype.ext (Prod.ext hlabelSecond hsecond)
    have hcolSecond := hij.1.symm.trans (hsecond.trans hkl.1)
    have hcol : j.val.2 = l.val.2 :=
      Subtype.ext (Prod.ext hlabelFirst hcolSecond)
    exact ⟨Subtype.ext (hM.2.1 i.property k.property hrow),
      Subtype.ext (hM.2.2 j.property l.property hcol)⟩

theorem det_matrixNTransposeMatchingMinor_ne_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C))
    (hM : Bipartite.IsMatching (matrixNTransposeSupport r R C) M) :
    (matrixNTransposeMatchingMinor r R C M).det ≠ 0 := by
  classical
  have hdiag : ∀ e : ↥M, matrixNTransposeSupport r R C e.val.1 e.val.2 :=
    fun e => hM.1 e.val e.property
  change (supportedVariableMatrix (R := ℝ)
    (fun e f : ↥M => matrixNTransposeSupport r R C e.val.1 f.val.2)
    (fun e f : ↥M =>
      (Sum.inr (f.val.2.val.2, e.val.1.val.2) : CoefficientVariables X))).det ≠ 0
  apply det_blockSupportedVariables_ne_zero _ _
    (fun e : ↥M => (Fintype.equivFin X) e.val.1.val.1)
  · exact hdiag
  · intro i j hij
    exact congrArg (Fintype.equivFin X) (hij.1.symm.trans (hdiag j).1)
  · intro i j k l hij hkl hblock hlabel
    have hfirst : i.val.1.val.1 = k.val.1.val.1 :=
      (Fintype.equivFin X).injective hblock
    have hp : (j.val.2.val.2, i.val.1.val.2) =
        (l.val.2.val.2, k.val.1.val.2) := Sum.inr.inj hlabel
    have hlabelFirst := congrArg (fun p : X × X => p.1) hp
    have hlabelSecond := congrArg (fun p : X × X => p.2) hp
    have hrow : i.val.1 = k.val.1 :=
      Subtype.ext (Prod.ext hfirst hlabelSecond)
    have hcolFirst := hij.1.trans (hfirst.trans hkl.1.symm)
    have hcol : j.val.2 = l.val.2 :=
      Subtype.ext (Prod.ext hcolFirst hlabelFirst)
    exact ⟨Subtype.ext (hM.2.1 i.property k.property hrow),
      Subtype.ext (hM.2.2 j.property l.property hcol)⟩

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankColumns
namespace OAI

namespace SeymourSecondNeighborhood

open scoped Matrix

variable {I J K κ : Type*} [Fintype I] [Fintype J] [Field K]
variable [Fintype κ] [DecidableEq κ]

omit [Fintype I] [Fintype J] in
theorem selectedColumns_linearIndependent_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) :
    LinearIndependent K (M.submatrix id c).col := by
  apply LinearIndependent.of_comp (LinearMap.funLeft K K r)
  change LinearIndependent K (M.submatrix r c).col
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

theorem selectedColumns_span_eq_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ) :
    Submodule.span K (Set.range (M.submatrix id c).col) =
      Submodule.span K (Set.range M.col) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨c j, rfl⟩
  · calc
      Module.finrank K (Submodule.span K (Set.range M.col)) = M.rank :=
        (Matrix.rank_eq_finrank_span_cols M).symm
      _ ≤ Fintype.card κ := hrank
      _ = Module.finrank K (Submodule.span K (Set.range (M.submatrix id c).col)) :=
        (finrank_span_eq_card
          (selectedColumns_linearIndependent_of_det_ne_zero M r c hdet)).symm

theorem selectedColumns_range_eq_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ) :
    LinearMap.range (M.submatrix id c).mulVecLin = LinearMap.range M.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  exact selectedColumns_span_eq_of_det_ne_zero M r c hdet hrank

theorem exists_selectedColumns_mulVec
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ)
    (x : J → K) :
    ∃ y : κ → K, M *ᵥ x = (M.submatrix id c) *ᵥ y := by
  have hx : M *ᵥ x ∈ LinearMap.range M.mulVecLin := ⟨x, rfl⟩
  rw [← selectedColumns_range_eq_of_det_ne_zero M r c hdet hrank] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.symm⟩

end SeymourSecondNeighborhood

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.GenericRankSelection
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matrixL_supported_on_matchingSupport (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    ∀ z left, ¬ matrixLSupport r R C z left →
      matrixL r R C (selectedA r v) z left = 0 := by
  classical
  intro z left hs
  by_cases hc : z.1.2 = left.1.2
  · have hr : ¬ r left.1.1 z.1.1 := fun hr => hs ⟨hc, hr⟩
    simp [matrixL, selectedA, hc, hr]
  · simp [matrixL, hc]

theorem matrixNTranspose_supported_on_matchingSupport (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    ∀ z right, ¬ matrixNTransposeSupport r R C z right →
      (matrixN r R C (selectedB r v))ᵀ z right = 0 := by
  classical
  intro z right hs
  by_cases hc : right.1.1 = z.1.1
  · have hr : ¬ r right.1.2 z.1.2 := fun hr => hs ⟨hc, hr⟩
    simp [Matrix.transpose_apply, matrixN, selectedB, hc, hr]
  · simp [Matrix.transpose_apply, matrixN, hc]

theorem exists_pruning_rank_coefficients
    (r : X → X → Prop) (R C : Finset (X × X))
    (α : Finset (↥(Z r R C) × ↥R)) (β : Finset (↥(Z r R C) × ↥C))
    (hα : IsMaximumMatching (matrixLSupport r R C) α)
    (hβ : IsMaximumMatching (matrixNTransposeSupport r R C) β) :
    ∃ v : CoefficientVariables X → ℝ,
      SupportedCoefficients r (selectedA r v) ∧
      SupportedCoefficients r (selectedB r v) ∧
      LocalMaximalRanks r R C (selectedB r v) ∧
      ((matrixL r R C (selectedA r v)).submatrix
        (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)).det ≠ 0 ∧
      (((matrixN r R C (selectedB r v))ᵀ).submatrix
        (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)).det ≠ 0 ∧
      (matrixL r R C (selectedA r v)).rank = α.card ∧
      ((matrixN r R C (selectedB r v))ᵀ).rank = β.card := by
  classical
  let extra : Bool → MvPolynomial (CoefficientVariables X) ℝ := fun t =>
    if t then (matrixLMatchingMinor r R C α).det
    else (matrixNTransposeMatchingMinor r R C β).det
  have hextra : ∀ t, extra t ≠ 0 := by
    intro t
    cases t with
    | false => exact det_matrixNTransposeMatchingMinor_ne_zero r R C β hβ.1
    | true => exact det_matrixLMatchingMinor_ne_zero r R C α hα.1
  obtain ⟨v, hv, ha, hb, hlocal⟩ :=
    exists_coefficients_localMaximalRanks r R C extra hextra
  have hdetL : ((matrixL r R C (selectedA r v)).submatrix
      (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)).det ≠ 0 := by
    have h := hv true
    change MvPolynomial.eval v (matrixLMatchingMinor r R C α).det ≠ 0 at h
    simpa only [← det_evalPolynomialMatrix, eval_matrixLMatchingMinor] using h
  have hdetN : (((matrixN r R C (selectedB r v))ᵀ).submatrix
      (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)).det ≠ 0 := by
    have h := hv false
    change MvPolynomial.eval v (matrixNTransposeMatchingMinor r R C β).det ≠ 0 at h
    simpa only [← det_evalPolynomialMatrix, eval_matrixNTransposeMatchingMinor] using h
  refine ⟨v, ha, hb, hlocal, hdetL, hdetN, ?_, ?_⟩
  · exact rank_eq_card_of_maximum_matching_minor hα _
      (matrixL_supported_on_matchingSupport r R C v) hdetL
  · exact rank_eq_card_of_maximum_matching_minor hβ _
      (matrixNTranspose_supported_on_matchingSupport r R C v) hdetN

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.KernelBasisLifts
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped BigOperators Matrix

variable {I J F κ E : Type*}
variable [Fintype J] [Fintype κ] [DecidableEq J] [Field F]

def extendSelected (col : κ → J) (y : κ → F) : J → F :=
  ∑ k, Pi.single (col k) (y k)

omit [Fintype J] in
theorem extendSelected_apply_of_ne (col : κ → J) (y : κ → F) (j : J)
    (hj : ∀ k, j ≠ col k) : extendSelected col y j = 0 := by
  simp only [extendSelected, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ =>
    Pi.single_eq_of_ne (M := fun _ : J => F) (hj k) (y k)

omit [Fintype J] in
theorem extendSelected_apply_selected (col : κ → J) (hcol : Function.Injective col)
    (y : κ → F) (k : κ) : extendSelected col y (col k) = y k := by
  classical
  simp only [extendSelected, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    exact Pi.single_eq_of_ne (M := fun _ : J => F) (fun h => hk' (hcol h).symm) (y k')
  · simp

theorem mulVec_extendSelected (M : Matrix I J F) (col : κ → J) (y : κ → F) :
    M *ᵥ extendSelected col y = (M.submatrix id col) *ᵥ y := by
  funext i
  change (M i) ⬝ᵥ (∑ k, Pi.single (col k) (y k)) =
    ∑ k, M i (col k) * y k
  simp only [dotProduct_sum, dotProduct_single]

noncomputable def liftCoefficients (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) : κ → F :=
  Classical.choose (cover (Pi.single j 1))

theorem liftCoefficients_spec (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    M *ᵥ Pi.single j 1 = (M.submatrix id col) *ᵥ liftCoefficients M col cover j :=
  Classical.choose_spec (cover (Pi.single j 1))

noncomputable def kernelLift (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) : J → F :=
  Pi.single j 1 - extendSelected col (liftCoefficients M col cover j)

theorem kernelLift_eq (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    kernelLift M col cover j =
      Pi.single j 1 - ∑ k, Pi.single (col k) (liftCoefficients M col cover j k) :=
  rfl

theorem mulVec_kernelLift (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    M *ᵥ kernelLift M col cover j = 0 := by
  rw [kernelLift, Matrix.mulVec_sub, mulVec_extendSelected,
    liftCoefficients_spec M col cover j, sub_self]

theorem kernelLift_apply_of_ne (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j j' : J)
    (hj' : ∀ k, j' ≠ col k) :
    kernelLift M col cover j j' = (Pi.single j 1 : J → F) j' := by
  change (Pi.single j 1 : J → F) j' -
    extendSelected col (liftCoefficients M col cover j) j' = _
  rw [extendSelected_apply_of_ne col _ j' hj', sub_zero]

theorem kernelLift_normalized [DecidableEq E]
    (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) (e f : E) :
    kernelLift M col cover (left e) (left f) = if e = f then 1 else 0 := by
  rw [kernelLift_apply_of_ne M col cover (left e) (left f) (hdisjoint f)]
  by_cases h : e = f
  · subst f
    simp
  · have hcoord : left f ≠ left e := fun hcoord => h (hleft hcoord).symm
    rw [Pi.single_eq_of_ne hcoord, if_neg h]

theorem exists_normalized_kernelLifts [DecidableEq E]
    (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) :
    ∃ U : E → J → F, (∀ e, M *ᵥ U e = 0) ∧
      (∀ e f, U e (left f) = if e = f then 1 else 0) := by
  refine ⟨fun e => kernelLift M col cover (left e), ?_, ?_⟩
  · intro e
    exact mulVec_kernelLift M col cover (left e)
  · intro e f
    exact kernelLift_normalized M col cover left hleft hdisjoint e f

theorem exists_normalized_kernelLifts_of_det_ne_zero
    [Fintype I] [DecidableEq κ] [DecidableEq E]
    (M : Matrix I J F) (row : κ → I) (col : κ → J)
    (hdet : (M.submatrix row col).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) :
    ∃ U : E → J → F, (∀ e, M *ᵥ U e = 0) ∧
      (∀ e f, U e (left f) = if e = f then 1 else 0) := by
  exact exists_normalized_kernelLifts M col
    (fun x => exists_selectedColumns_mulVec M row col hdet hrank x)
    left hleft hdisjoint

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.MatrixMapsCommute
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section

omit [Fintype X] [DecidableEq X] in
private theorem conflict_of_product_ne_zero
    (r : X → X → Prop) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (left right : X × X)
    (h : a left.1 right.1 * b right.2 left.2 ≠ 0) :
    Conflict r left right := by
  constructor
  · by_contra hn
    exact h (by rw [ha _ _ hn, zero_mul])
  · by_contra hn
    exact h (by rw [hb _ _ hn, mul_zero])

theorem matrixN_mul_matrixL_apply
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (right : {right : X × X // right ∈ C})
    (left : {left : X × X // left ∈ R}) :
    (matrixN r R C b * matrixL r R C a) right left =
      a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
  classical
  by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
  · rw [hprod, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hi : right.val.1 = z.val.1
    · by_cases hj : z.val.2 = left.val.2
      · rw [matrixN_apply, matrixL_apply, if_pos hi, if_pos hj, ← hi, hj, mul_comm]
        exact hprod
      · simp only [matrixL_apply, if_neg hj, mul_zero]
    · simp only [matrixN_apply, if_neg hi, zero_mul]
  · have hc : Conflict r left.val right.val :=
      conflict_of_product_ne_zero r a b ha hb left.val right.val hprod
    let z0 : {z : X × X // z ∈ Z r R C} :=
      ⟨(right.val.1, left.val.2),
        conflict_corner_mem_Z left.property right.property hc⟩
    calc
      (matrixN r R C b * matrixL r R C a) right left =
          matrixN r R C b right z0 * matrixL r R C a z0 left := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _) ?_
        intro z _ hne
        by_cases hi : right.val.1 = z.val.1
        · by_cases hj : z.val.2 = left.val.2
          · have heq : z = z0 := by
              apply Subtype.ext
              exact Prod.ext hi.symm hj
            exact (hne heq).elim
          · simp only [matrixL_apply, if_neg hj, mul_zero]
        · simp only [matrixN_apply, if_neg hi, zero_mul]
      _ = a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
        simp [matrixN_apply, matrixL_apply, z0, mul_comm]

theorem matrixA_mul_matrixB_apply
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (right : {right : X × X // right ∈ C})
    (left : {left : X × X // left ∈ R}) :
    (matrixA r R C a * matrixB r R C b) right left =
      a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
  classical
  by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
  · rw [hprod, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hs : right.val.2 = h.val.2
    · by_cases hp : h.val.1 = left.val.1
      · rw [matrixA_apply, matrixB_apply, if_pos hs, if_pos hp, ← hs, hp]
        exact hprod
      · simp only [matrixB_apply, if_neg hp, mul_zero]
    · simp only [matrixA_apply, if_neg hs, zero_mul]
  · have hc : Conflict r left.val right.val :=
      conflict_of_product_ne_zero r a b ha hb left.val right.val hprod
    let h0 : {h : X × X // h ∈ H r R C} :=
      ⟨(left.val.1, right.val.2),
        conflict_corner_mem_H left.property right.property hc⟩
    calc
      (matrixA r R C a * matrixB r R C b) right left =
          matrixA r R C a right h0 * matrixB r R C b h0 left := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _) ?_
        intro h _ hne
        by_cases hs : right.val.2 = h.val.2
        · by_cases hp : h.val.1 = left.val.1
          · have heq : h = h0 := by
              apply Subtype.ext
              exact Prod.ext hp hs.symm
            exact (hne heq).elim
          · simp only [matrixB_apply, if_neg hp, mul_zero]
        · simp only [matrixA_apply, if_neg hs, zero_mul]
      _ = a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
        simp [matrixA_apply, matrixB_apply, h0]

theorem matrixN_mul_matrixL_eq_matrixA_mul_matrixB
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b) :
    matrixN r R C b * matrixL r R C a = matrixA r R C a * matrixB r R C b := by
  ext right left
  rw [matrixN_mul_matrixL_apply r R C a b ha hb,
    matrixA_mul_matrixB_apply r R C a b ha hb]

end
end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.KernelIndependence
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section

theorem kernelB_vanishes_at_matched_left
    (r : X → X → Prop) (R C : Finset (X × X)) (b : X → X → ℝ)
    (hb : SupportedCoefficients r b) (hmax : LocalMaximalRanks r R C b)
    (left : ↥R) (right : ↥C) (hc : Conflict r left.val right.val)
    (v : ↥C → ℝ) (hv : (matrixN r R C b)ᵀ *ᵥ v = 0)
    (hcoordinate : v right = 1)
    (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0) : u left = 0 := by
  have h := conflict_kernel_product_eq_zero r R C b hb hmax
    u hu v hv left right hc
  simpa only [hcoordinate, mul_one] using h

theorem matrixB_lifts_linearIndependent
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (b : X → X → ℝ)
    (hb : SupportedCoefficients r b) (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    LinearIndependent ℝ (fun e => matrixB r R C b *ᵥ U e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro coefficients hrelation e
  let u : ↥R → ℝ := ∑ f, coefficients f • U f
  have hu : matrixB r R C b *ᵥ u = 0 := by
    change (matrixB r R C b).mulVecLin (∑ f, coefficients f • U f) = 0
    simpa only [map_sum, map_smul, Matrix.mulVecLin_apply] using hrelation
  have hzero : u (left e) = 0 :=
    kernelB_vanishes_at_matched_left r R C b hb hmax
      (left e) (right e) (hconflict e) (W e) (hW e) (hWcoordinate e) u hu
  have hcoordinate : u (left e) = coefficients e := by
    simp [u, Finset.sum_apply, Pi.smul_apply, hUcoordinate, smul_eq_mul, mul_ite]
  exact hcoordinate.symm.trans hzero

theorem matrixB_lift_mem_ker_matrixA
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (u : ↥R → ℝ) (hu : matrixL r R C a *ᵥ u = 0) :
    matrixB r R C b *ᵥ u ∈ LinearMap.ker (matrixA r R C a).mulVecLin := by
  rw [LinearMap.mem_ker]
  change matrixA r R C a *ᵥ (matrixB r R C b *ᵥ u) = 0
  rw [Matrix.mulVec_mulVec,
    ← matrixN_mul_matrixL_eq_matrixA_mul_matrixB r R C a b ha hb,
    ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

theorem card_le_finrank_ker_matrixA_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E ≤ Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) := by
  let images : E → LinearMap.ker (matrixA r R C a).mulVecLin := fun e =>
    ⟨matrixB r R C b *ᵥ U e,
      matrixB_lift_mem_ker_matrixA r R C a b ha hb (U e) (hU e)⟩
  have hindependent : LinearIndependent ℝ images := by
    apply LinearIndependent.of_comp (LinearMap.ker (matrixA r R C a).mulVecLin).subtype
    change LinearIndependent ℝ (fun e => matrixB r R C b *ᵥ U e)
    exact matrixB_lifts_linearIndependent r R C b hb hmax left right U W
      hW hWcoordinate hUcoordinate hconflict
  exact hindependent.fintype_card_le_finrank

theorem card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E + (matrixN r R C b * matrixL r R C a).rank ≤ (H r R C).card := by
  have hcard := card_le_finrank_ker_matrixA_of_lifts r R C a b ha hb hmax
    left right U W hU hW hWcoordinate hUcoordinate hconflict
  have hnull : (matrixA r R C a).rank +
      Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) = (H r R C).card := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker (matrixA r R C a).mulVecLin
  rw [matrixN_mul_matrixL_eq_matrixA_mul_matrixB r R C a b ha hb]
  calc
    Fintype.card E + (matrixA r R C a * matrixB r R C b).rank ≤
        Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) +
          (matrixA r R C a).rank :=
      Nat.add_le_add hcard (Matrix.rank_mul_le_left _ _)
    _ = (matrixA r R C a).rank +
        Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) := Nat.add_comm _ _
    _ = (H r R C).card := hnull

end
end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.CompositeRankBound
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped Classical

noncomputable section

theorem matrix_rank_add_rank_le_rank_mul_add_card
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (L : Matrix J I ℝ) (N : Matrix K J ℝ) :
    L.rank + N.rank ≤ (N * L).rank + Fintype.card J := by
  let S : Submodule ℝ (J → ℝ) := LinearMap.range L.mulVecLin
  let restricted : S →ₗ[ℝ] (K → ℝ) := N.mulVecLin.domRestrict S
  have hrange : LinearMap.range restricted = LinearMap.range (N * L).mulVecLin := by
    dsimp only [restricted]
    rw [LinearMap.range_domRestrict, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hkernel : Module.finrank ℝ (LinearMap.ker restricted) ≤
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker restricted)]
    change Module.finrank ℝ
      ((LinearMap.ker (N.mulVecLin.domRestrict S)).map S.subtype) ≤ _
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have hrestricted : (N * L).rank +
      Module.finrank ℝ (LinearMap.ker restricted) = L.rank := by
    change Module.finrank ℝ (LinearMap.range (N * L).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker restricted) = Module.finrank ℝ S
    rw [← hrange]
    exact LinearMap.finrank_range_add_finrank_ker restricted
  have hfull : N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) =
      Fintype.card J := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  calc
    L.rank + N.rank =
        ((N * L).rank + Module.finrank ℝ (LinearMap.ker restricted)) + N.rank := by
      rw [hrestricted]
    _ ≤ ((N * L).rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin)) + N.rank :=
      Nat.add_le_add_right (Nat.add_le_add_left hkernel _) _
    _ = (N * L).rank +
        (Module.finrank ℝ (LinearMap.ker N.mulVecLin) + N.rank) := Nat.add_assoc _ _ _
    _ = (N * L).rank + Fintype.card J := by
      rw [Nat.add_comm (Module.finrank ℝ (LinearMap.ker N.mulVecLin)) N.rank, hfull]

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matrixL_rank_add_matrixN_rank_le_rank_composite_add_card_Z
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ) :
    (matrixL r R C a).rank + (matrixN r R C b).rank ≤
      (matrixN r R C b * matrixL r R C a).rank + (Z r R C).card := by
  simpa only [Fintype.card_coe] using
    matrix_rank_add_rank_le_rank_mul_add_card (matrixL r R C a) (matrixN r R C b)

theorem card_add_rank_matrixL_add_rank_matrixN_le_card_Z_add_card_H_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E + (matrixL r R C a).rank + (matrixN r R C b).rank ≤
      (Z r R C).card + (H r R C).card := by
  have hcomposite := matrixL_rank_add_matrixN_rank_le_rank_composite_add_card_Z
    r R C a b
  have hkernel := card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts
    r R C a b ha hb hmax left right U W hU hW hWcoordinate hUcoordinate hconflict
  calc
    Fintype.card E + (matrixL r R C a).rank + (matrixN r R C b).rank =
        Fintype.card E + ((matrixL r R C a).rank + (matrixN r R C b).rank) :=
      Nat.add_assoc _ _ _
    _ ≤ Fintype.card E +
        ((matrixN r R C b * matrixL r R C a).rank + (Z r R C).card) :=
      Nat.add_le_add_left hcomposite _
    _ = (Fintype.card E + (matrixN r R C b * matrixL r R C a).rank) +
        (Z r R C).card := (Nat.add_assoc _ _ _).symm
    _ ≤ (H r R C).card + (Z r R C).card := Nat.add_le_add_right hkernel _
    _ = (Z r R C).card + (H r R C).card := Nat.add_comm _ _

end
end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.RankBoundFromMinors
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Matrix

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]

theorem original_add_auxiliary_card_le_corners
    (r : X → X → Prop) (R C : Finset (X × X))
    (α : Finset (↥(Z r R C) × ↥R)) (β : Finset (↥(Z r R C) × ↥C))
    (hα : Bipartite.IsMaximumMatching (matrixLSupport r R C) α)
    (hβ : Bipartite.IsMaximumMatching (matrixNTransposeSupport r R C) β)
    (left : E → ↥R) (right : E → ↥C)
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hleft_disjoint : ∀ e (f : ↥α), left e ≠ f.1.2)
    (hright_disjoint : ∀ e (f : ↥β), right e ≠ f.1.2)
    (hconflict : ∀ e, Conflict r (left e).1 (right e).1) :
    Fintype.card E + α.card + β.card ≤ (Z r R C).card + (H r R C).card := by
  classical
  obtain ⟨v, ha, hb, hmax, hdetL, hdetN, hrankL, hrankN⟩ :=
    exists_pruning_rank_coefficients r R C α β hα hβ
  have hupperL : (matrixL r R C (selectedA r v)).rank ≤ Fintype.card ↥α := by
    simpa only [Fintype.card_coe] using hrankL.le
  have hupperN : ((matrixN r R C (selectedB r v))ᵀ).rank ≤ Fintype.card ↥β := by
    simpa only [Fintype.card_coe] using hrankN.le
  obtain ⟨U, hU, hUcoordinate⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (matrixL r R C (selectedA r v)) (fun f : ↥α => f.1.1)
    (fun f : ↥α => f.1.2) hdetL hupperL left hleft hleft_disjoint
  obtain ⟨W, hW, hWcoordinate⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (matrixN r R C (selectedB r v))ᵀ (fun f : ↥β => f.1.1)
    (fun f : ↥β => f.1.2) hdetN hupperN right hright hright_disjoint
  have hbound := card_add_rank_matrixL_add_rank_matrixN_le_card_Z_add_card_H_of_lifts
    r R C (selectedA r v) (selectedB r v) ha hb hmax left right U W
    hU hW (fun e => by simpa using hWcoordinate e e) hUcoordinate hconflict
  have hrankN' : (matrixN r R C (selectedB r v)).rank = β.card := by
    simpa only [Matrix.rank_transpose] using hrankN
  simpa only [hrankL, hrankN'] using hbound

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.AugmentedRankBound
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem augmented_matching_card_le_corners
    (r : X → X → Prop) (R C : Finset (X × X))
    (M : Finset (LeftVertex r R C × RightVertex r R C))
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hα : IsMaximumMatching (AlphaRelation r R C) (alphaEdges M))
    (hβ : IsMaximumMatching (BetaRelation r R C) (betaEdges M)) :
    M.card ≤ (Z r R C).card + (H r R C).card := by
  classical
  have hαrelation : matrixLSupport r R C = AlphaRelation r R C := by
    funext z a
    exact propext (matrixLSupport_iff_leftCovers r R C z a)
  have hβrelation : matrixNTransposeSupport r R C = BetaRelation r R C := by
    funext z b
    exact propext (matrixNTransposeSupport_iff_rightCovers r R C z b)
  have hα' : IsMaximumMatching (matrixLSupport r R C) (alphaEdges M) := by
    rw [hαrelation]
    exact hα
  have hβ' : IsMaximumMatching (matrixNTransposeSupport r R C) (betaEdges M) := by
    rw [hβrelation]
    exact hβ
  have hOriginal := originalEdges_isMatching hM
  have hleft : Function.Injective (fun e : ↥(originalEdges M) => e.val.1) := by
    intro e f hef
    apply Subtype.ext
    exact hOriginal.2.1 e.property f.property hef
  have hright : Function.Injective (fun e : ↥(originalEdges M) => e.val.2) := by
    intro e f hef
    apply Subtype.ext
    exact hOriginal.2.2 e.property f.property hef
  have hbound := original_add_auxiliary_card_le_corners
    r R C (alphaEdges M) (betaEdges M) hα' hβ'
    (fun e : ↥(originalEdges M) => e.val.1)
    (fun e : ↥(originalEdges M) => e.val.2) hleft hright
    (fun e f => original_alpha_left_ne hM e.property f.property)
    (fun e f => original_beta_right_ne hM e.property f.property)
    (fun e => hOriginal.1 e.val e.property)
  rw [augmented_matching_card hM]
  simpa only [Fintype.card_coe] using hbound

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.CoverPruning
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_pruning_of_augmented_cover
    (r : V → V → Prop) (R C : Finset (V × V))
    (A : Finset (LeftVertex r R C)) (B : Finset (RightVertex r R C))
    (hcover : IsVertexCover (AugmentedEdge r R C) A B)
    (hA : ∀ a ∈ A, ∃ b, AugmentedEdge r R C a b)
    (hB : ∀ b ∈ B, ∃ a, AugmentedEdge r R C a b)
    (hbound : A.card + B.card ≤ (H r R C).card + (Z r R C).card) :
    ∃ R' C', PruningResult r R C R' C' := by
  classical
  let DR : Finset (V × V) := A.toLeft.image (fun a : R => (a : V × V))
  let DC : Finset (V × V) := B.toLeft.image (fun b : C => (b : V × V))
  let R' : Finset (V × V) := R \ DR
  let C' : Finset (V × V) := C \ DC
  have hDR : DR ⊆ R := by
    intro a ha
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    exact a'.property
  have hDC : DC ⊆ C := by
    intro b hb
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    exact b'.property
  have hR' : R' ⊆ R := Finset.sdiff_subset
  have hC' : C' ⊆ C := Finset.sdiff_subset
  have hsurvL (a : R) (ha : (a : V × V) ∈ R') : Sum.inl a ∉ A := by
    intro haA
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr haA))
  have hsurvR (b : C) (hb : (b : V × V) ∈ C') : Sum.inl b ∉ B := by
    intro hbB
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hbB))
  have hconflictFree : ConflictFree r R' C' := by
    intro a ha b hb hab
    let a' : R := ⟨a, hR' ha⟩
    let b' : C := ⟨b, hC' hb⟩
    rcases hcover (Sum.inl a') (Sum.inl b') hab with haA | hbB
    · exact hsurvL a' ha haA
    · exact hsurvR b' hb hbB
  have hretainL : ∀ a ∈ R, (∀ b ∈ C, ¬ Conflict r a b) → a ∈ R' := by
    intro a ha hfree
    apply Finset.mem_sdiff.mpr
    refine ⟨ha, ?_⟩
    intro haDR
    obtain ⟨a', haA, hval⟩ := Finset.mem_image.mp haDR
    obtain ⟨b, hab⟩ := hA (Sum.inl a') (Finset.mem_toLeft.mp haA)
    cases b with
    | inl b =>
        change Conflict r (a' : V × V) (b : V × V) at hab
        apply hfree b b.property
        simpa only [hval] using hab
    | inr z =>
        change LeftCovers r (a' : V × V) (z : V × V) at hab
        apply conflictFree_left_not_covers_Z hfree z.property
        simpa only [hval] using hab
  have hretainR : ∀ b ∈ C, (∀ a ∈ R, ¬ Conflict r a b) → b ∈ C' := by
    intro b hb hfree
    apply Finset.mem_sdiff.mpr
    refine ⟨hb, ?_⟩
    intro hbDC
    obtain ⟨b', hbB, hval⟩ := Finset.mem_image.mp hbDC
    obtain ⟨a, hab⟩ := hB (Sum.inl b') (Finset.mem_toLeft.mp hbB)
    cases a with
    | inl a =>
        change Conflict r (a : V × V) (b' : V × V) at hab
        apply hfree a a.property
        simpa only [hval] using hab
    | inr z =>
        change RightCovers r (b' : V × V) (z : V × V) at hab
        apply conflictFree_right_not_covers_Z hfree z.property
        simpa only [hval] using hab
  let T : Finset (V × V) := (Z r R C).filter (Covered r R' C')
  have hcharged : T ⊆ (A.toRight ∪ B.toRight).image
      (fun z : Z r R C => (z : V × V)) := by
    intro z hz
    obtain ⟨hzZ, hzcovered⟩ := Finset.mem_filter.mp hz
    let z' : Z r R C := ⟨z, hzZ⟩
    apply Finset.mem_image.mpr
    refine ⟨z', ?_, rfl⟩
    rcases hzcovered with hzL | hzR
    · obtain ⟨a, ha, haz⟩ := exists_leftCovers_iff.mpr hzL
      let a' : R := ⟨a, hR' ha⟩
      have hzB : Sum.inr z' ∈ B :=
        (hcover (Sum.inl a') (Sum.inr z') haz).resolve_left (hsurvL a' ha)
      exact Finset.mem_union_right _ (Finset.mem_toRight.mpr hzB)
    · obtain ⟨b, hb, hbz⟩ := exists_rightCovers_iff.mpr hzR
      let b' : C := ⟨b, hC' hb⟩
      have hzA : Sum.inr z' ∈ A :=
        (hcover (Sum.inr z') (Sum.inl b') hbz).resolve_right (hsurvR b' hb)
      exact Finset.mem_union_left _ (Finset.mem_toRight.mpr hzA)
  have hTcard : T.card ≤ A.toRight.card + B.toRight.card := by
    calc
      T.card ≤ ((A.toRight ∪ B.toRight).image
          (fun z : Z r R C => (z : V × V))).card := Finset.card_le_card hcharged
      _ = (A.toRight ∪ B.toRight).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      _ ≤ A.toRight.card + B.toRight.card := Finset.card_union_le _ _
  have hpartition : T.card + (uncoveredZ r R C R' C').card = (Z r R C).card := by
    exact Finset.card_filter_add_card_filter_not
      (s := Z r R C) (Covered r R' C')
  have hdelL : (R \ R').card = A.toLeft.card := by
    change (R \ (R \ DR)).card = A.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDR]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hdelR : (C \ C').card = B.toLeft.card := by
    change (C \ (C \ DC)).card = B.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDC]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hAsplit : A.toLeft.card + A.toRight.card = A.card :=
    Finset.card_toLeft_add_card_toRight
  have hBsplit : B.toLeft.card + B.toRight.card = B.card :=
    Finset.card_toLeft_add_card_toRight
  refine ⟨R', C', hR', hC', hconflictFree, hretainL, hretainR, ?_⟩
  rw [hdelL, hdelR]
  omega

theorem exists_pruning_of_augmented_matching_bound
    (r : V → V → Prop) (R C : Finset (V × V))
    (M : Finset (LeftVertex r R C × RightVertex r R C))
    (hM : IsMaximumMatching (AugmentedEdge r R C) M)
    (hbound : M.card ≤ (H r R C).card + (Z r R C).card) :
    ∃ R' C', PruningResult r R C R' C' := by
  classical
  obtain ⟨A, B, hcover, hcard, hA, hB⟩ :=
    exists_vertexCover_card_eq_of_isMaximumMatching hM
  exact exists_pruning_of_augmented_cover r R C A B hcover hA hB
    (hcard.trans_le hbound)

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Pruning
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pruning (r : X → X → Prop) : PruningStatement r := by
  intro R C
  obtain ⟨M, hM, hα, hβ⟩ := exists_augmented_maximum_matching r R C
  apply exists_pruning_of_augmented_matching_bound r R C M hM
  simpa only [Nat.add_comm] using
    augmented_matching_card_le_corners r R C M hM.1 hα hβ

end SeymourSecondNeighborhood.Pruning

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.ExtremalImages
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def diagonal : Finset (V × V) :=
  Finset.univ.filter (fun z => z.1 = z.2)

def column (P : Finset (V × V)) (j : V) : Finset V :=
  Finset.univ.filter (fun p => (p, j) ∈ P)

def row (Q : Finset (V × V)) (i : V) : Finset V :=
  Finset.univ.filter (fun s => (i, s) ∈ Q)

@[simp] theorem mem_diagonal {z : V × V} :
    z ∈ diagonal ↔ z.1 = z.2 := by
  simp [diagonal]

@[simp] theorem diagonal_mem (v : V) : (v, v) ∈ (diagonal : Finset (V × V)) := by
  exact mem_diagonal.mpr rfl

@[simp] theorem mem_column {P : Finset (V × V)} {j p : V} :
    p ∈ column P j ↔ (p, j) ∈ P := by
  simp [column]

@[simp] theorem mem_row {Q : Finset (V × V)} {i s : V} :
    s ∈ row Q i ↔ (i, s) ∈ Q := by
  simp [row]

@[simp] theorem column_leftImage (r : V → V → Prop) (P : Finset (V × V)) (j : V) :
    column (leftImage r P) j = image r (column P j) := by
  classical
  ext i
  simp

@[simp] theorem row_rightImage (r : V → V → Prop) (Q : Finset (V × V)) (i : V) :
    row (rightImage r Q) i = image r (row Q i) := by
  classical
  ext j
  simp

theorem card_eq_sum_card_column (P : Finset (V × V)) :
    P.card = ∑ j : V, (column P j).card := by
  classical
  simpa only [← Finset.card_eq_sum_ones] using
    (Finset.sum_finset_product_right P Finset.univ (column P)
      (by intro z; simp) (f := fun _ => (1 : ℕ)))

theorem card_eq_sum_card_row (Q : Finset (V × V)) :
    Q.card = ∑ i : V, (row Q i).card := by
  classical
  simpa only [← Finset.card_eq_sum_ones] using
    (Finset.sum_finset_product Q Finset.univ (row Q)
      (by intro z; simp) (f := fun _ => (1 : ℕ)))

theorem strict_leftImage_growth [Nonempty V]
    (r : V → V → Prop) (P : Finset (V × V)) (hgrowth : StrictSubsetGrowth r)
    (hnonempty : ∀ j, (column P j).Nonempty)
    (hproper : ∀ j, column P j ≠ Finset.univ) :
    P.card + (leftImage r (leftImage r P)).card < 2 * (leftImage r P).card := by
  classical
  have hsum :
      (∑ j : V, ((column P j).card + (column (leftImage r (leftImage r P)) j).card)) <
        ∑ j : V, 2 * (column (leftImage r P) j).card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    simpa only [column_leftImage] using
      hgrowth (column P j) (hnonempty j) (hproper j)
  simpa only [Nat.two_mul, Finset.sum_add_distrib, ← card_eq_sum_card_column] using hsum

theorem strict_rightImage_growth [Nonempty V]
    (r : V → V → Prop) (Q : Finset (V × V)) (hgrowth : StrictSubsetGrowth r)
    (hnonempty : ∀ i, (row Q i).Nonempty)
    (hproper : ∀ i, row Q i ≠ Finset.univ) :
    Q.card + (rightImage r (rightImage r Q)).card < 2 * (rightImage r Q).card := by
  classical
  have hsum :
      (∑ i : V, ((row Q i).card + (row (rightImage r (rightImage r Q)) i).card)) <
        ∑ i : V, 2 * (row (rightImage r Q) i).card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    simpa only [row_rightImage] using
      hgrowth (row Q i) (hnonempty i) (hproper i)
  simpa only [Nat.two_mul, Finset.sum_add_distrib, ← card_eq_sum_card_row] using hsum

end
end SeymourSecondNeighborhood.Extremal

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.ExtremalCompatibility
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

abbrev Compatible (r : V → V → Prop) (P Q : Finset (V × V)) : Prop :=
  ConflictFree r P Q

structure Admissible (r : V → V → Prop) (P Q : Finset (V × V)) : Prop where
  compatible : Compatible r P Q
  diagonal_left : diagonal ⊆ P
  diagonal_right : diagonal ⊆ Q

def leftCandidate (r : V → V → Prop) (Q : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ rightImage r (rightImage r Q)

def rightCandidate (r : V → V → Prop) (P : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ leftImage r (leftImage r P)

def uncovered (r : V → V → Prop) (P Q : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ (leftImage r P ∪ rightImage r Q)

@[simp] theorem mem_leftCandidate {r : V → V → Prop} {Q : Finset (V × V)}
    {z : V × V} : z ∈ leftCandidate r Q ↔ z ∉ rightImage r (rightImage r Q) := by
  classical
  simp [leftCandidate]

@[simp] theorem mem_rightCandidate {r : V → V → Prop} {P : Finset (V × V)}
    {z : V × V} : z ∈ rightCandidate r P ↔ z ∉ leftImage r (leftImage r P) := by
  classical
  simp [rightCandidate]

@[simp] theorem mem_uncovered {r : V → V → Prop} {P Q : Finset (V × V)}
    {z : V × V} : z ∈ uncovered r P Q ↔ ¬ Covered r P Q z := by
  classical
  simp [uncovered, Covered]

theorem diagonal_compatible {r : V → V → Prop} (hr : IsOriented r) :
    Compatible r (diagonal : Finset (V × V)) diagonal := by
  intro a ha b hb hc
  have ha' := mem_diagonal.mp ha
  have hb' := mem_diagonal.mp hb
  have hreverse : r b.1 a.1 := by
    simpa only [← ha', ← hb'] using hc.2
  exact hr.asymmetric hc.1 hreverse

theorem diagonal_admissible {r : V → V → Prop} (hr : IsOriented r) :
    Admissible r (diagonal : Finset (V × V)) diagonal where
  compatible := diagonal_compatible hr
  diagonal_left := fun _ h => h
  diagonal_right := fun _ h => h

theorem column_nonempty_of_diagonal {P : Finset (V × V)}
    (hP : diagonal ⊆ P) (j : V) : (column P j).Nonempty := by
  refine ⟨j, mem_column.mpr ?_⟩
  exact hP (diagonal_mem j)

theorem row_nonempty_of_diagonal {Q : Finset (V × V)}
    (hQ : diagonal ⊆ Q) (i : V) : (row Q i).Nonempty := by
  refine ⟨i, mem_row.mpr ?_⟩
  exact hQ (diagonal_mem i)

theorem column_ne_univ_of_compatible {r : V → V → Prop} {P Q : Finset (V × V)}
    (hc : Compatible r P Q) (hQ : diagonal ⊆ Q)
    (hpos : PositiveIndegree r) (j : V) : column P j ≠ Finset.univ := by
  intro hfull
  obtain ⟨w, hwj⟩ := hpos j
  obtain ⟨p, hpw⟩ := hpos w
  have hp : (p, j) ∈ P := by
    apply mem_column.mp
    rw [hfull]
    exact Finset.mem_univ p
  exact hc (p, j) hp (w, w) (hQ (diagonal_mem w)) ⟨hpw, hwj⟩

theorem row_ne_univ_of_compatible {r : V → V → Prop} {P Q : Finset (V × V)}
    (hc : Compatible r P Q) (hP : diagonal ⊆ P)
    (hpos : PositiveIndegree r) (i : V) : row Q i ≠ Finset.univ := by
  intro hfull
  obtain ⟨w, hwi⟩ := hpos i
  obtain ⟨s, hsw⟩ := hpos w
  have hs : (i, s) ∈ Q := by
    apply mem_row.mp
    rw [hfull]
    exact Finset.mem_univ s
  exact hc (w, w) (hP (diagonal_mem w)) (i, s) hs ⟨hwi, hsw⟩

theorem Admissible.strict_leftImage_growth [Nonempty V]
    {r : V → V → Prop} {P Q : Finset (V × V)} (h : Admissible r P Q)
    (hpos : PositiveIndegree r) (hgrowth : StrictSubsetGrowth r) :
    P.card + (leftImage r (leftImage r P)).card < 2 * (leftImage r P).card :=
  Extremal.strict_leftImage_growth r P hgrowth
    (column_nonempty_of_diagonal h.diagonal_left)
    (column_ne_univ_of_compatible h.compatible h.diagonal_right hpos)

theorem Admissible.strict_rightImage_growth [Nonempty V]
    {r : V → V → Prop} {P Q : Finset (V × V)} (h : Admissible r P Q)
    (hpos : PositiveIndegree r) (hgrowth : StrictSubsetGrowth r) :
    Q.card + (rightImage r (rightImage r Q)).card < 2 * (rightImage r Q).card :=
  Extremal.strict_rightImage_growth r Q hgrowth
    (row_nonempty_of_diagonal h.diagonal_right)
    (row_ne_univ_of_compatible h.compatible h.diagonal_left hpos)

theorem diagonal_subset_leftCandidate {r : V → V → Prop}
    {P Q : Finset (V × V)} (hc : Compatible r P Q) (hP : diagonal ⊆ P) :
    diagonal ⊆ leftCandidate r Q := by
  intro z hz
  rcases z with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hz
  subst w
  apply mem_leftCandidate.mpr
  intro hsecond
  obtain ⟨s, hvs, hsv⟩ := mem_rightImage.mp hsecond
  have hleft : (v, s) ∈ leftImage r P :=
    mem_leftImage.mpr ⟨s, hP (diagonal_mem s), hsv⟩
  exact Finset.disjoint_left.mp (conflictFree_iff_disjoint.mp hc) hleft hvs

theorem diagonal_subset_rightCandidate {r : V → V → Prop}
    {P Q : Finset (V × V)} (hc : Compatible r P Q) (hQ : diagonal ⊆ Q) :
    diagonal ⊆ rightCandidate r P := by
  intro z hz
  rcases z with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hz
  subst w
  apply mem_rightCandidate.mpr
  intro hsecond
  obtain ⟨p, hpv, hpvArc⟩ := mem_leftImage.mp hsecond
  have hright : (p, v) ∈ rightImage r Q :=
    mem_rightImage.mpr ⟨p, hQ (diagonal_mem p), hpvArc⟩
  exact Finset.disjoint_left.mp (conflictFree_iff_disjoint.mp hc) hpv hright

theorem diagonal_left_conflictFree {r : V → V → Prop} {P : Finset (V × V)}
    (hP : diagonal ⊆ P) {a : V × V} (ha : a ∈ diagonal) :
    ∀ b ∈ rightCandidate r P, ¬ Conflict r a b := by
  rcases a with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp ha
  subst w
  intro b hb hc
  apply mem_rightCandidate.mp hb
  apply mem_leftImage.mpr
  refine ⟨v, ?_, hc.1⟩
  exact mem_leftImage.mpr ⟨b.2, hP (diagonal_mem b.2), hc.2⟩

theorem diagonal_right_conflictFree {r : V → V → Prop} {Q : Finset (V × V)}
    (hQ : diagonal ⊆ Q) {b : V × V} (hb : b ∈ diagonal) :
    ∀ a ∈ leftCandidate r Q, ¬ Conflict r a b := by
  rcases b with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hb
  subst w
  intro a ha hc
  apply mem_leftCandidate.mp ha
  apply mem_rightImage.mpr
  refine ⟨v, ?_, hc.2⟩
  exact mem_rightImage.mpr ⟨a.1, hQ (diagonal_mem a.1), hc.1⟩

theorem H_candidates_subset_uncovered (r : V → V → Prop) (P Q : Finset (V × V)) :
    H r (leftCandidate r Q) (rightCandidate r P) ⊆ uncovered r P Q := by
  intro z hz
  obtain ⟨i, j, hleft, hright, hpi, hsj⟩ := mem_H.mp hz
  apply mem_uncovered.mpr
  intro hcovered
  rcases hcovered with hcovered | hcovered
  · apply mem_rightCandidate.mp hright
    exact mem_leftImage.mpr ⟨z.1, hcovered, hpi⟩
  · apply mem_leftCandidate.mp hleft
    exact mem_rightImage.mpr ⟨z.2, hcovered, hsj⟩

theorem H_candidates_card_le_uncovered (r : V → V → Prop) (P Q : Finset (V × V)) :
    (H r (leftCandidate r Q) (rightCandidate r P)).card ≤ (uncovered r P Q).card :=
  Finset.card_le_card (H_candidates_subset_uncovered r P Q)

theorem uncoveredZ_subset_uncovered (r : V → V → Prop)
    (R C P' Q' : Finset (V × V)) : uncoveredZ r R C P' Q' ⊆ uncovered r P' Q' := by
  intro z hz
  exact mem_uncovered.mpr (mem_uncoveredZ.mp hz).2

theorem uncoveredZ_card_le_uncovered (r : V → V → Prop)
    (R C P' Q' : Finset (V × V)) :
    (uncoveredZ r R C P' Q').card ≤ (uncovered r P' Q').card :=
  Finset.card_le_card (uncoveredZ_subset_uncovered r R C P' Q')

theorem pruning_preserves_diagonal {r : V → V → Prop}
    {P Q P' Q' : Finset (V × V)} (h : Admissible r P Q)
    (hp : PruningResult r (leftCandidate r Q) (rightCandidate r P) P' Q') :
    Admissible r P' Q' where
  compatible := hp.no_conflicts
  diagonal_left := by
    intro a ha
    exact hp.retain_left a
      (diagonal_subset_leftCandidate h.compatible h.diagonal_left ha)
      (diagonal_left_conflictFree h.diagonal_left ha)
  diagonal_right := by
    intro b hb
    exact hp.retain_right b
      (diagonal_subset_rightCandidate h.compatible h.diagonal_right hb)
      (diagonal_right_conflictFree h.diagonal_right hb)

end
end SeymourSecondNeighborhood.Extremal

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.ExtremalCounting
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def uncoveredCount (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  (Finset.univ \ (leftImage r P ∪ rightImage r Q)).card

def objective (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  P.card + Q.card + uncoveredCount r P Q

theorem uncoveredCount_add_images {r : V → V → Prop} {P Q : Finset (V × V)}
    (h : ConflictFree r P Q) :
    uncoveredCount r P Q + (leftImage r P).card + (rightImage r Q).card =
      (Finset.univ : Finset (V × V)).card := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (leftImage r P ∪ rightImage r Q))
  rw [Finset.card_union_of_disjoint (conflictFree_iff_disjoint.mp h)] at hc
  simpa only [uncoveredCount, Nat.add_assoc] using hc

theorem uncoveredZ_card_le (r : V → V → Prop) (R C P Q : Finset (V × V)) :
    (uncoveredZ r R C P Q).card ≤ uncoveredCount r P Q := by
  classical
  apply Finset.card_le_card
  intro z hz
  obtain ⟨_, hn⟩ := mem_uncoveredZ.mp hz
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h =>
    hn (Finset.mem_union.mp h)⟩

theorem objective_lt_of_pruning {r : V → V → Prop}
    {P Q R C P' Q' : Finset (V × V)}
    (hpr : PruningResult r R C P' Q')
    (hH : (H r R C).card ≤ uncoveredCount r P Q)
    (hgain : P.card + Q.card + 2 * uncoveredCount r P Q < R.card + C.card) :
    objective r P Q < objective r P' Q' := by
  have hZ := uncoveredZ_card_le r R C P' Q'
  have hR := Finset.card_sdiff_add_card_eq_card hpr.subset_left
  have hC := Finset.card_sdiff_add_card_eq_card hpr.subset_right
  have hdel := hpr.deletion_bound
  unfold objective
  omega

theorem exists_maximizing_pair (r : V → V → Prop)
    (admissible : Finset (V × V) → Finset (V × V) → Prop)
    (hex : ∃ P Q, admissible P Q) :
    ∃ P Q, admissible P Q ∧ ∀ P' Q', admissible P' Q' →
      objective r P' Q' ≤ objective r P Q := by
  classical
  let candidates : Finset (Finset (V × V) × Finset (V × V)) :=
    Finset.univ.filter fun p => admissible p.1 p.2
  have hne : candidates.Nonempty := by
    obtain ⟨P, Q, h⟩ := hex
    exact ⟨(P, Q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨p, hp, hmax⟩ := candidates.exists_max_image
    (fun p => objective r p.1 p.2) hne
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  intro P Q h
  exact hmax (P, Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

end

end SeymourSecondNeighborhood.Extremal

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.ExtremalContradiction
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem complement_gain {r : V → V → Prop} {P Q : Finset (V × V)}
    (h : Admissible r P Q) (hpos : PositiveIndegree r)
    (hgrowth : StrictSubsetGrowth r) :
    P.card + Q.card + 2 * uncoveredCount r P Q <
      (leftCandidate r Q).card + (rightCandidate r P).card := by
  classical
  have hleft := h.strict_leftImage_growth hpos hgrowth
  have hright := h.strict_rightImage_growth hpos hgrowth
  have huncovered := uncoveredCount_add_images h.compatible
  have hR : (leftCandidate r Q).card +
      (rightImage r (rightImage r Q)).card = (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hC : (rightCandidate r P).card +
      (leftImage r (leftImage r P)).card = (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  omega

theorem no_strictSubsetGrowth_of_pruning {r : V → V → Prop}
    (hr : IsOriented r) (hpos : PositiveIndegree r)
    (hprune : PruningStatement r) : ¬ StrictSubsetGrowth r := by
  classical
  intro hgrowth
  obtain ⟨P, Q, h, hmax⟩ := exists_maximizing_pair r (Admissible r)
    ⟨diagonal, diagonal, diagonal_admissible hr⟩
  obtain ⟨P', Q', hp⟩ := hprune (leftCandidate r Q) (rightCandidate r P)
  have hnext : Admissible r P' Q' := pruning_preserves_diagonal h hp
  have hH : (H r (leftCandidate r Q) (rightCandidate r P)).card ≤
      uncoveredCount r P Q := by
    exact H_candidates_card_le_uncovered r P Q
  have hbetter := objective_lt_of_pruning hp hH (complement_gain h hpos hgrowth)
  exact (not_lt_of_ge (hmax P' Q' hnext)) hbetter

end SeymourSecondNeighborhood.Extremal

end OAI

-- Source module: OAI.Combinatorics.SecondNeighborhood.Main
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem exists_goodVertex (r : V → V → Prop) (hr : IsOriented r) :
    ∃ v, GoodVertex r v := by
  classical
  by_contra h
  have hcounter : Counterexample r := (counterexample_iff_not_conjecture r).mpr h
  obtain ⟨n, hn, g, hg, hpos, hgrowth⟩ := counterexample_reduction hr hcounter
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Extremal.no_strictSubsetGrowth_of_pruning hg hpos (Pruning.pruning g) hgrowth

end SeymourSecondNeighborhood

end OAI

namespace CHShen
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open scoped BigOperators
/-- No injective cycle up to the given length. -/
def Free {V : Type} (G : Digraph V) (K : ℕ) := ¬∃ l, l ≤ K ∧ HasDirectedCycleOfLength G l

theorem free_hom {V W : Type} {G : Digraph V} {Q : Digraph W}
    (p : V → W) (edges : ∀ x y, G.Adj x y → Q.Adj (p x) (p y)) (hl : ∀ x, ¬Q.Adj x x)
    {K : ℕ} (hn : Free Q K) : Free G K := by
  rintro ⟨t,ht,ht2,c,_,step⟩
  have tn : 0 < t := by omega
  let : NeZero t := ⟨by omega⟩
  let ix (a : ℕ) : Fin t := ⟨a % t,Nat.mod_lt _ tn⟩
  have suc (a : ℕ) : ix (a+1) = finRotate t (ix a) := by
    apply Fin.ext
    simp [ix,finRotate_apply,Fin.val_add,Nat.add_mod]
  let f (a : ℕ) := p (c (ix a))
  have close : f t = f 0 := by simp [f,ix]
  have steps (a : ℕ) (_ : a < t) : Q.Adj (f a) (f (a+1)) := by
    dsimp only [f]
    rw [suc]
    exact edges _ _ (step _)
  obtain ⟨l,ll,hc⟩ := cycle_of_closed_walk Q hl t f tn close steps
  exact hn ⟨l,ll.trans ht,hc⟩

/-- Exterior out-boundary of a vertex set `A`. -/
def nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, G.Adj x y)

/-- Forward breadth-first out-ball of radius `k` around `v`. -/
def ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => ball G v k ∪ nextLayer G (ball G v k)

/-- Exact distance layer `k` from `v`. -/
def layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => nextLayer G (ball G v k)

/-- Previous out-ball `B (k - 1)`, with `prevBall G v 0 = ∅`. -/
def prevBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => ball G v k

lemma mem_nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) (y : V) :
    y ∈ nextLayer G A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
  simp [nextLayer]

lemma disjoint_ball_layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    Disjoint (ball G v k) (layer G v (k + 1)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hyB hyL
  exact ((mem_nextLayer G (ball G v k) y).mp hyL).1 hyB

lemma card_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (ball G v (k + 1)).card = (ball G v k).card + (layer G v (k + 1)).card := by
  change (ball G v k ∪ layer G v (k + 1)).card = _
  exact Finset.card_union_of_disjoint (disjoint_ball_layer G v k)

lemma ball_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Monotone (ball G v) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Finset.subset_union_left

lemma self_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ ball G v k :=
  ball_mono G v (Nat.zero_le k) (Finset.mem_singleton_self v)

lemma prevBall_subset_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : prevBall G v k ⊆ ball G v k := by
  cases k with
  | zero => exact Finset.empty_subset _
  | succ k => exact ball_mono G v (Nat.le_succ k)

lemma adj_mem_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x y : V} (hx : x ∈ ball G v k) (hxy : G.Adj x y) :
    y ∈ ball G v (k + 1) := by
  by_cases hy : y ∈ ball G v k
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ ((mem_nextLayer G (ball G v k) y).mpr ⟨hy, x, hx, hxy⟩)

lemma walk_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x : V} (hx : x ∈ ball G v k) :
    ∃ m ≤ k, ∃ f : ℕ → V, f 0 = v ∧ f m = x ∧ ∀ i < m, G.Adj (f i) (f (i + 1)) := by
  induction k generalizing x with
  | zero =>
    have hxv : x = v := Finset.mem_singleton.mp hx
    exact ⟨0, le_rfl, fun _ => v, rfl, hxv.symm, by simp⟩
  | succ k ih =>
    rcases Finset.mem_union.mp hx with hxB | hxL
    · obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hxB
      exact ⟨m, by omega, f, h0, hm', hstep⟩
    · obtain ⟨_, y, hyB, hyx⟩ := (mem_nextLayer G (ball G v k) x).mp hxL
      obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hyB
      let g : ℕ → V := fun i => if i = m + 1 then x else f i
      refine ⟨m + 1, by omega, g, ?_, ?_, ?_⟩
      · simp [g, h0]
      · simp [g]
      · intro i hi
        by_cases him : i = m
        · subst i
          simpa [g, hm'] using hyx
        · have hi1 : i ≠ m + 1 := by omega
          simpa [g, him, hi1] using hstep i (by omega)

lemma not_adj_root_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) {K : ℕ}
    (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
    (v : V) {j : ℕ} (hj : j + 1 ≤ K) {x : V} (hx : x ∈ ball G v j) :
    ¬ G.Adj x v := by
  intro hxv
  obtain ⟨m, hm, f, h0, hm', hstep⟩ := walk_of_mem_ball G v j hx
  let g : ℕ → V := fun i => if i = m + 1 then v else f i
  have hg0 : g 0 = v := by simp [g, h0]
  have hgm : g (m + 1) = g 0 := by simp [g, hg0]
  have hgstep : ∀ i < m + 1, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    by_cases him : i = m
    · subst i
      simpa [g, hm'] using hxv
    · have hi1 : i ≠ m + 1 := by omega
      simpa [g, him, hi1] using hstep i (by omega)
  obtain ⟨l, hl, hcyc⟩ := cycle_of_closed_walk G hloop (m + 1) g (by omega) hgm hgstep
  exact hno ⟨l, by omega, hcyc⟩

lemma layer_one_eq_outNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (v : V) :
    layer G v 1 = Finset.univ.filter (G.Adj v) := by
  ext y
  simp only [layer, mem_nextLayer, ball, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, x, rfl, hxy⟩
    exact hxy
  · intro hvy
    exact ⟨fun h => hloop v (h ▸ hvy), v, rfl, hvy⟩

lemma outdegree_induced_eq_of_subset {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
    @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x =
      outdegree G x.1 := by
  unfold outdegree
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, hx y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

lemma outdegree_le_induced_add_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S E : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S ∨ y ∈ E) :
    outdegree G x.1 ≤
      @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x +
        E.card := by
  let D : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.filter (G.Adj x.1) ⊆
      (Finset.univ.filter (D.Adj x)).map e ∪ E := by
    intro y hy
    have hxy := (Finset.mem_filter.mp hy).2
    rcases hx y hxy with hyS | hyE
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
    · exact Finset.mem_union_right _ hyE
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_map, outdegree] using hle

/-- In an extremal graph a thin pair of consecutive layers forces a large explored ball. -/
theorem no_two_balls {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {a b K : ℕ} (budget : a+b ≤ K) (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) (v x : V)
    (fwd : x ∈ ball G v a) (ret : v ∈ ball G x b) : x = v := by
  by_contra diff
  obtain ⟨m,hm,f,f0,fm,steps⟩ := walk_of_mem_ball G v a fwd
  obtain ⟨l,hl',g,g0,gl,gsteps⟩ := walk_of_mem_ball G x b ret
  have mpos : 0 < m := by
    by_contra! zero
    have e : m=0 := by omega
    exact diff (fm.symm.trans (e ▸ f0))
  let z (i : ℕ) := if i < m then f i else g (i-m)
  have endpt : z (m+l) = z 0 := by simp [z,mpos,g0,gl,f0]
  have walk (i : ℕ) (hi : i < m+l) : G.Adj (z i) (z (i+1)) := by
    by_cases h : i+1 < m
    · simpa [z,h,show i < m by omega] using steps i (by omega)
    by_cases e : i+1=m
    · have link : f (i+1) = g 0 := by rw [e,fm,g0]
      simpa [z,h,show i < m by omega,show i+1-m=0 by omega,←link] using steps i (by omega)
    · have id : i+1-m=i-m+1 := by omega
      simp only [z,if_neg (by omega : ¬i < m),if_neg h,id]
      exact gsteps _ (by omega)
  obtain ⟨t,ht,cy⟩ := cycle_of_closed_walk G hl (m+l) z (by omega) endpt walk
  exact hn ⟨t,by omega,cy⟩

theorem balls_count {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K F H : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    (first : ∀ v, F ≤ (ball G v a).card) (last : ∀ v, H ≤ (ball G v b).card) :
    F+H ≤ Fintype.card V + 1 := by
  classical
  let I (v : V) := univ.filter (fun x => v ∈ ball G x b)
  have cap (v : V) : (ball G v a).card + (I v).card ≤ Fintype.card V+1 := by
    have inside : ball G v a ∩ I v ⊆ {v} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 (mem_filter.mp (mem_inter.mp hx).2).2)
    have overlap :=  card_le_card inside
    have union := card_le_univ (ball G v a ∪ I v)
    have incl := card_union_add_card_inter (ball G v a) (I v)
    simp only [card_singleton] at overlap
    omega
  have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    congr 1
    funext x
    simp [← sum_filter]
  have lo := sum_le_sum (s := (univ : Finset V)) (fun v _ => Nat.add_le_add (first v) (last v))
  have hi := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,exchange] at lo hi
  by_contra! bad
  have cp := Fintype.card_pos (α := V)
  nlinarith

theorem tight_ball {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
    (near : Fintype.card V+1 ≤ P+Q) (v : V) : (ball G v b).card=Q := by
  classical
  let I (u : V) : Finset V := univ.filter (fun x : V => u ∈ ball G x b)
  have cap (u : V) : (I u).card ≤ Q := by
    have overlap : ball G u a ∩ I u ⊆ {u} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn u x (mem_inter.mp hx).1 (mem_filter.mp (mem_inter.mp hx).2).2)
    have s := card_le_card overlap
    have t := card_le_univ (ball G u a ∪ I u)
    have card := card_union_add_card_inter (ball G u a) (I u)
    simp only [card_singleton] at s
    have := first u
    omega
  have exchange : ∑ u, (I u).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp
  have sumCap := sum_le_sum (s := (univ : Finset V)) (fun x _ => cap x)
  rw [exchange] at sumCap
  by_contra diff
  have strict := sum_lt_sum (s := (univ : Finset V)) (fun x _ => last x)
    ⟨v,mem_univ _,lt_of_le_of_ne (last v) (Ne.symm diff)⟩
  omega

theorem shen_cycle {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r K : ℕ) (hr : 1 ≤ r) (hK : 2*(r-1) ≤ K) (order : Fintype.card V ≤ r*K)
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ t ≤ K, HasDirectedCycleOfLength G t := OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.shen_cycle G r K hr hK order hl hd
end CHShen

namespace CHShen
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1 OAI.SeymourSecondNeighborhood
open scoped BigOperators

theorem six_balls {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 1 ≤ r) (six : r ≤ 6)
    (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=r) :
    Free G 3 → (∀ v, 2*r ≤ (ball G v 2).card) ∧ ∃ v, 2*r+1 ≤ (ball G v 2).card := by
  classical
  intro hn
  have anti {x y : V} (xy : G.Adj x y) : ¬G.Adj y x := by
    exact not_adj_root_of_mem_ball G hl hn x (j:=1) (by decide)
      (adj_mem_ball_succ G x 0 (self_mem_ball G x 0) xy)
  have oriented : IsOriented G.Adj := ⟨hl,fun xy => anti xy⟩
  have s1 (v : V) : (layer G v 1).card=r := by rw [layer_one_eq_outNeighbors G hl]; exact reg v
  have b1 (v : V) : (ball G v 1).card=1+r := by
    have eq := card_ball_succ G v 0
    change (ball G v 1).card=({v}:Finset V).card+(layer G v 1).card at eq
    simpa [s1] using eq
  have b2 (v : V) : 2*r ≤ (ball G v 2).card := by
    by_contra! small
    let S := layer G v 1
    let E := layer G v 2
    have es := card_ball_succ G v 1
    change (ball G v 2).card=(ball G v 1).card+E.card at es
    rw [b1] at es
    let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have ss : S.card=r := s1 v
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
    letI : Nonempty S := ⟨⟨x,hx⟩⟩
    have dd (x : S) : 2 ≤ outdegree D x := by
      have cut (y : V) (xy : G.Adj x.val y) : y∈S ∨ y∈E := by
        have inside := adj_mem_ball_succ G v 1 (mem_union_right _ x.property) xy
        rcases mem_union.mp inside with early|late
        · rcases mem_union.mp early with base|l
          · have eq : y=v := mem_singleton.mp base
            subst y
            have vx : G.Adj v x.val := by
              have hh := x.property
              change x.val ∈ layer G v 1 at hh
              rw [layer_one_eq_outNeighbors G hl] at hh
              exact (mem_filter.mp hh).2
            exact False.elim (anti vx xy)
          · exact Or.inl l
        · exact Or.inr late
      have lim := outdegree_le_induced_add_outside G S E x cut
      change outdegree G x.val ≤ outdegree D x + E.card at lim
      rw [reg] at lim
      omega
    have free : Free D 3 := free_hom Subtype.val (fun _ _ e => e) hl (show Free G 3 from hn)
    exact (show Free D 3 from free) (shen_cycle D 2 3 (by decide) (by decide) (by rw [Fintype.card_coe]; omega) (fun x => hl x.val) dd)
  obtain ⟨v,good⟩ := exists_goodVertex G.Adj oriented
  have first : firstNeighbors G.Adj v=layer G v 1 := by
    rw [layer_one_eq_outNeighbors G hl]
    ext x
    simp [firstNeighbors]
  have sub : secondNeighbors G.Adj v ⊆ layer G v 2 := by
    intro y hy
    obtain ⟨ne,notArc,x,vx,xy⟩ := mem_secondNeighbors.mp hy
    apply (mem_nextLayer G _ _).mpr
    refine ⟨?_,x,adj_mem_ball_succ G v 0 (self_mem_ball G v 0) vx,xy⟩
    intro early
    rcases mem_union.mp early with base|l
    · exact ne (mem_singleton.mp base)
    · change y∈layer G v 1 at l
      rw [layer_one_eq_outNeighbors G hl] at l
      exact notArc (mem_filter.mp l).2
  change (firstNeighbors G.Adj v).card ≤ (secondNeighbors G.Adj v).card at good
  rw [first,s1] at good
  have eq := card_ball_succ G v 1
  change (ball G v 2).card=(ball G v 1).card+(layer G v 2).card at eq
  rw [b1] at eq
  have le := card_le_card sub
  exact ⟨b2,v,by omega⟩

theorem six_short {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (r K : ℕ) (hr : 1 ≤ r) (six : r ≤ 6) (range : (K=3 ∧ Fintype.card V ≤ 3*r) ∨ (K=4 ∧ Fintype.card V < 4*r))
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, r ≤ outdegree G x) :
    ∃ l ≤ K, HasDirectedCycleOfLength G l := by
  classical
  by_contra hn
  choose S sub card using fun x => Finset.exists_subset_card_eq (hd x)
  let D : Digraph V := ⟨fun x y => y∈S x⟩
  letI : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (y∈S x))
  have arcs (x y : V) (e : D.Adj x y) : G.Adj x y := (mem_filter.mp (sub x e)).2
  have reg (x : V) : outdegree D x=r := by simpa [outdegree,D] using card x
  have dl (x : V) (e : D.Adj x x) : False := hl x (arcs _ _ e)
  have free : Free D K := free_hom id arcs hl hn
  have free3 : Free D 3 := fun ⟨t,ht,cy⟩ => free ⟨t,by rcases range with h|h <;> omega,cy⟩
  obtain ⟨all,w,high⟩ := six_balls D r hr six dl reg free3
  rcases range with ⟨rfl,size⟩|⟨rfl,size⟩
  · have b1 (v : V) : 1+r ≤ (ball D v 1).card := by
      have eq := card_ball_succ D v 0
      change (ball D v 1).card=({v}:Finset V).card+(layer D v 1).card at eq
      rw [layer_one_eq_outNeighbors D dl] at eq
      change (ball D v 1).card=({v}:Finset V).card+outdegree D v at eq
      simpa [reg] using eq.ge
    have exact := tight_ball D (by decide : 1+2 ≤ 3) dl free b1 all (by omega) w
    omega
  · have exact := tight_ball D (by decide : 2+2 ≤ 4) dl free all all (by omega) w
    omega
end CHShen

namespace CHProfile
open Finset
open scoped BigOperators

def demand {k : ℕ} (δ : ℕ) (H : Finset (Fin k)) (j : Fin k) : ℕ := if j∈H then 6 else δ
def leastOut {k : ℕ} (δ : ℕ) (H : Finset (Fin k)) (j : Fin k) : ℕ := demand δ H j-j.val
def available {k : ℕ} (δ : ℕ) (H : Finset (Fin k)) (j : Fin k) (i : ℕ) : ℕ :=
  (univ.filter (fun t : Fin k => t<j ∧ (i=0 ∨ leastOut δ H t=0 ∨ i+leastOut δ H t ≤ 4))).card
def maximumIn {k : ℕ} (g δ : ℕ) (H : Finset (Fin k)) (j : Fin k) : ℕ :=
  (range (g+1)).sup (fun i =>
    let n := demand δ H j - available δ H j i
    if i=0 ∨ n=0 ∨ i+n ≤ 3 then i else 0)
def impossible (g k δ : ℕ) : Prop :=
  ∀ H : Finset (Fin k), (∑ j, maximumIn g δ H j) < 5*(6-H.card)+(g-(6-H.card))*(δ-1)
instance (g k δ : ℕ) : Decidable (impossible g k δ) := by unfold impossible; infer_instance

set_option maxHeartbeats 2000000 in
theorem table : impossible 6 6 2 ∧ impossible 7 5 1 ∧ impossible 7 6 2 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem high_table : ∀ H : Finset (Fin 6), H.card < 6 →
    (∑ j, min (6-H.card) (maximumIn 6 1 H j)) < 5*(6-H.card) := by decide +kernel

theorem max_bound {k : ℕ} (g δ : ℕ) (H : Finset (Fin k)) (i o d : Fin k → ℕ)
    (ic : ∀ j, i j ≤ g) (mix : ∀ j, i j=0 ∨ o j=0 ∨ i j+o j ≤ 3)
    (degree : ∀ j, demand δ H j ≤ o j+d j) (order : ∀ j, d j ≤ j.val)
    (cap : ∀ j, d j ≤ (univ.filter (fun t : Fin k => t<j ∧ (i j=0 ∨ o t=0 ∨ i j+o t ≤ 4))).card)
    (j : Fin k) : i j ≤ maximumIn g δ H j := by
  have low (t : Fin k) : leastOut δ H t ≤ o t := by
    dsimp [leastOut]
    have := degree t
    have := order t
    omega
  have smaller : d j ≤ available δ H j (i j) := by
    apply (cap j).trans
    apply card_le_card
    intro t ht
    obtain ⟨_,lt,arc⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt,?_⟩
    have := low t
    omega
  have need : demand δ H j-available δ H j (i j) ≤ o j := by have := degree j; omega
  have ok : i j=0 ∨ demand δ H j-available δ H j (i j)=0 ∨ i j+(demand δ H j-available δ H j (i j)) ≤ 3 := by
    have := mix j
    omega
  let f (v : ℕ) := if v=0 ∨ demand δ H j-available δ H j v=0 ∨ v+(demand δ H j-available δ H j v) ≤ 3 then v else 0
  have le := Finset.le_sup (f:=f) (Finset.mem_range.mpr (Nat.lt_succ_of_le (ic j)))
  change f (i j) ≤ maximumIn g δ H j at le
  simpa only [f,if_pos ok] using le
end CHProfile

namespace CHProfile
open Finset CHShen OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators

theorem ordered_impossible {g k : ℕ} (δ : ℕ) (C : Finset (Fin g)) (H : Finset (Fin k))
    (high : C.card+H.card=6) (blocked : impossible g k δ)
    (a : Fin g → Fin k → Prop) [DecidableRel a] (b : Fin k → Fin g → Prop) [DecidableRel b]
    (e : Fin k → Fin k → Prop) [DecidableRel e]
    (earlier : ∀ x y, e x y → y<x)
    (cycle : ∀ z, demand δ C z ≤ 1+(univ.filter (a z)).card)
    (outside : ∀ x, demand δ H x ≤ (univ.filter (b x)).card+(univ.filter (e x)).card)
    (mix : ∀ x, let i := (univ.filter (fun z => a z x)).card; let o := (univ.filter (b x)).card
      i=0 ∨ o=0 ∨ i+o ≤ 3)
    (cross : ∀ x y, e x y → let i := (univ.filter (fun z => a z x)).card; let o := (univ.filter (b y)).card
      i=0 ∨ o=0 ∨ i+o ≤ 4) : False := by
  classical
  let i (x : Fin k) := (univ.filter (fun z => a z x)).card
  let o (x : Fin k) := (univ.filter (b x)).card
  let d (x : Fin k) := (univ.filter (e x)).card
  have ic (x) : i x ≤ g := by simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun z => a z x))
  have order (x : Fin k) : d x ≤ x.val := by
    have sub : univ.filter (e x) ⊆ Iio x := fun y hy => mem_Iio.mpr (earlier _ _ (mem_filter.mp hy).2)
    simpa [d] using card_le_card sub
  have cap (x : Fin k) : d x ≤ (univ.filter (fun t => t<x ∧ (i x=0 ∨ o t=0 ∨ i x+o t ≤ 4))).card := by
    apply card_le_card
    intro y hy
    have h := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,earlier _ _ h,cross x y h⟩
  have max := sum_le_sum (s:=(univ:Finset (Fin k))) (fun x _ => max_bound g δ H i o d ic mix outside order cap x)
  have tot : (∑ x, i x)=∑ z, (univ.filter (a z)).card := by simp only [i,card_filter]; rw [sum_comm]
  have lower (z : Fin g) : (if z∈C then 5 else δ-1) ≤ (univ.filter (a z)).card := by
    have pos := cycle z
    dsimp [demand] at pos
    split_ifs at * <;> omega
  have lo := sum_le_sum (s:=(univ:Finset (Fin g))) (fun z _ => lower z)
  have value : (∑ z : Fin g, if z∈C then 5 else δ-1) = 5*C.card+(g-C.card)*(δ-1) := by
    rw [sum_ite]
    simp [filter_not,card_sdiff_of_subset (subset_univ C),Nat.mul_comm]
  rw [value,←tot] at lo
  have no := blocked H
  have h0 : 6-H.card=C.card := by omega
  rw [h0] at no
  omega


def jump {g : ℕ} [NeZero g] (j : Fin g) (h : ℕ) : Fin g :=
  ⟨(j.val+h)%g,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne g))⟩

def forbidden {g : ℕ} [NeZero g] (O : Finset (Fin g)) (t : Fin 2) :=
  univ.filter (fun i : Fin g => ∃ j∈O, ∃ h : Fin (g-2-t.val), jump j h.val=i)

def expansion (g : ℕ) [NeZero g] : Prop :=
  ∀ O : Finset (Fin g), O.Nonempty → ∀ t : Fin 2,
    min g (O.card+(g-3-t.val)) ≤ (forbidden O t).card
instance (g : ℕ) [NeZero g] : Decidable (expansion g) := by unfold expansion; infer_instance

set_option maxHeartbeats 1000000 in
theorem expand_short : expansion 6 ∧ expansion 7 := by decide +kernel

section Cycle
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
variable {g : ℕ} [NeZero g] (c : Fin g → V) (ce : ∀ j, G.Adj (c j) (c (jump j 1)))

include ce in
theorem along (i : Fin g) (h : ℕ) : c (jump i h) ∈ ball G (c i) h := by
  induction h with
  | zero =>
    have eq : jump i 0=i := by apply Fin.ext; simp [jump,Nat.mod_eq_of_lt i.isLt]
    rw [eq]
    exact self_mem_ball G (c i) 0
  | succ h ih =>
    have eq : jump (jump i h) 1=jump i (h+1) := by
      apply Fin.ext
      simp only [jump]
      rw [Nat.mod_add_mod]
      congr 1
    rw [←eq]
    exact adj_mem_ball_succ G _ _ ih (ce _)

def incoming (x : V) := univ.filter (fun j : Fin g => G.Adj (c j) x)
def outgoing (x : V) := univ.filter (fun j : Fin g => G.Adj x (c j))

theorem cross_count (expand : expansion g) (I O : Finset (Fin g)) (t : Fin 2)
    (inPos : I.Nonempty) (outPos : O.Nonempty) (notMem : ∀ i∈I, i∉forbidden O t) :
    I.card+O.card ≤ 3+t.val := by
  have dis := Finset.disjoint_left.mpr notMem
  have cap := card_le_univ (I ∪ forbidden O t)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at cap
  have bound := expand O outPos t
  have pos := card_pos.mpr inPos
  omega

include ce in
theorem attachment (expand : expansion g) (hl : ∀ x, ¬G.Adj x x) (hn : Free G (g-1)) (x : V) :
    (incoming G c x).card=0 ∨ (outgoing G c x).card=0 ∨ (incoming G c x).card+(outgoing G c x).card ≤ 3 := by
  by_cases zero : (incoming G c x).card=0 ∨ (outgoing G c x).card=0
  · tauto
  right; right
  apply cross_count expand _ _ (0 : Fin 2) (card_pos.mp (by omega)) (card_pos.mp (by omega))
  intro i hi bad
  obtain ⟨_,j,hj,h,eq⟩ := mem_filter.mp bad
  subst i
  have reach := adj_mem_ball_succ G (c j) h.val (along G c ce j h.val) (mem_filter.mp hi).2
  have le : h.val+1+1 ≤ g-1 := by have := h.isLt; simp at this; omega
  exact not_adj_root_of_mem_ball G hl hn (c j) le reach (mem_filter.mp hj).2

include ce in
theorem attachment_arc (expand : expansion g) (hl : ∀ x, ¬G.Adj x x) (hn : Free G (g-1))
    {x y : V} (xy : G.Adj x y) : (incoming G c x).card=0 ∨ (outgoing G c y).card=0 ∨
    (incoming G c x).card+(outgoing G c y).card ≤ 4 := by
  by_cases zero : (incoming G c x).card=0 ∨ (outgoing G c y).card=0
  · tauto
  right; right
  apply cross_count expand _ _ (1 : Fin 2) (card_pos.mp (by omega)) (card_pos.mp (by omega))
  intro i hi bad
  obtain ⟨_,j,hj,h,eq⟩ := mem_filter.mp bad
  subst i
  have reach := adj_mem_ball_succ G (c j) h.val (along G c ce j h.val) (mem_filter.mp hi).2
  have reach2 := adj_mem_ball_succ G (c j) (h.val+1) reach xy
  have le : h.val+1+1+1 ≤ g-1 := by have := h.isLt; simp at this; omega
  exact not_adj_root_of_mem_ball G hl hn (c j) le reach2 (mem_filter.mp hj).2
end Cycle

/-- Remove successive sinks. In the resulting order each arc points towards an earlier element. -/
theorem sink_order {V : Type} [DecidableEq V] (a : V → V → Prop) (X : Finset V)
    (sink : ∀ T : Finset V, T ⊆ X → T.Nonempty → ∃ x∈T, ∀ y∈T, ¬a x y) :
    ∃ L : List V, L.Nodup ∧ L.toFinset=X ∧ L.Pairwise (fun x y => ¬a x y) := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases empty : X=∅
    · exact ⟨[],by simp,by simp [empty],by simp⟩
    obtain ⟨x,hx,none⟩ := sink X (Subset.rfl) (nonempty_iff_ne_empty.mpr empty)
    let R := X.erase x
    have sub : R ⊂ X := erase_ssubset hx
    obtain ⟨L,nd,eq,order⟩ := ih R sub (fun T ht => sink T (ht.trans sub.1))
    have away : x∉L := by
      intro h
      have hc : x∈L.toFinset := List.mem_toFinset.mpr h
      rw [eq] at hc
      exact (mem_erase.mp hc).1 rfl
    refine ⟨x::L,List.nodup_cons.mpr ⟨away,nd⟩,?_,List.pairwise_cons.mpr ⟨?_,order⟩⟩
    · simp [eq,R,insert_erase hx]
    · intro y hy
      have cc := List.mem_toFinset.mpr hy
      rw [eq] at cc
      exact none y (sub.1 cc)



theorem ordered_labels {V : Type} [DecidableEq V] (a : V → V → Prop) (X : Finset V)
    (loop : ∀ x, ¬a x x) (k : ℕ) (size : X.card=k)
    (sink : ∀ T : Finset V, T ⊆ X → T.Nonempty → ∃ x∈T, ∀ y∈T, ¬a x y) :
    ∃ f : Fin k → V, Function.Injective f ∧ univ.image f=X ∧ ∀ x y, a (f x) (f y) → y<x := by
  classical
  obtain ⟨L,nd,eq,order⟩ := sink_order a X sink
  have len : L.length=k := by rw [←size,←eq,List.toFinset_card_of_nodup nd]
  rw [←len]
  refine ⟨L.get,nd.injective_get,?_,?_⟩
  · ext v
    simp only [mem_image,mem_univ,true_and,←eq,List.mem_toFinset]
    exact List.mem_iff_get.symm
  · intro x y edge
    rcases lt_trichotomy y x with lt|eq|gt
    · exact lt
    · subst y; exact False.elim (loop _ edge)
    · exact False.elim ((List.pairwise_iff_get.mp order) _ _ gt edge)

theorem label_filter {V : Type} [DecidableEq V] {k : ℕ} (f : Fin k → V) (inj : Function.Injective f)
    (p : V → Prop) [DecidablePred p] :
    ((univ.image f).filter p).card = (univ.filter (fun i => p (f i))).card := by
  have eq : (univ.image f).filter p = (univ.filter (fun i => p (f i))).image f := by
    ext v
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩; exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩; exact ⟨⟨i,rfl⟩,h⟩
  rw [eq,card_image_of_injective _ inj]

theorem label_partition {V : Type} [Fintype V] [DecidableEq V] {g k : ℕ}
    (c : Fin g → V) (f : Fin k → V) (ci : Function.Injective c) (fi : Function.Injective f)
    (outside : univ.image f=(univ.image c)ᶜ) (p : V → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun j => p (c j))).card+(univ.filter (fun j => p (f j))).card := by
  rw [←label_filter c ci p,←label_filter f fi p,outside]
  let A := univ.image c
  change _ = (A.filter p).card + (Aᶜ.filter p).card
  have d : Disjoint (A.filter p) (Aᶜ.filter p) :=
    Finset.disjoint_left.mpr (fun _ h h' => (mem_compl.mp (mem_filter.mp h').1) (mem_filter.mp h).1)
  rw [←card_union_of_disjoint d,←filter_union,union_compl]


section Assembly
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
variable {g k δ : ℕ} [NeZero g] (c : Fin g → V) (f : Fin k → V)
variable (ci : Function.Injective c) (fi : Function.Injective f)
variable (partition : univ.image f=(univ.image c)ᶜ)
variable (ce : ∀ j, G.Adj (c j) (c (jump j 1)))
variable (chord : ∀ j, (univ.filter (fun i => G.Adj (c j) (c i))).card ≤ 1)
variable (hl : ∀ x, ¬G.Adj x x) (hn : Free G (g-1))
variable (δmin : ∀ x, δ ≤ outdegree G x)
variable (U : Finset V) (Usize : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x)
include ci fi partition ce chord hl hn δmin Usize heavy in
theorem cycle_obstruction (blocked : impossible g k δ) (expand : expansion g)
    (order : ∀ x y, G.Adj (f x) (f y) → y<x) : False := by
  classical
  let C := univ.filter (fun j => c j ∈ U)
  let H := univ.filter (fun j => f j ∈ U)
  have num := label_partition c f ci fi partition (fun x => x∈U)
  have six : C.card+H.card=6 := by simpa [C,H,←num] using Usize
  apply ordered_impossible δ C H six blocked (fun z x => G.Adj (c z) (f x))
    (fun x z => G.Adj (f x) (c z)) (fun x y => G.Adj (f x) (f y)) order
  · intro j
    have bound : demand δ C j ≤ outdegree G (c j) := by
      by_cases h : c j∈U
      · simpa [demand,C,h] using heavy _ h
      · simpa [demand,C,h] using δmin (c j)
    have part := label_partition c f ci fi partition (G.Adj (c j))
    change outdegree G (c j)=_ at part
    have one := chord j
    omega
  · intro j
    rw [←label_partition c f ci fi partition (G.Adj (f j))]
    by_cases h : f j∈U
    · simpa [demand,H,h,outdegree] using heavy _ h
    · simpa [demand,H,h,outdegree] using δmin (f j)
  · exact fun x => attachment G c ce expand hl hn (f x)
  · exact fun x y edge => attachment_arc G c ce expand hl hn edge
end Assembly

end CHProfile

namespace CHProfile
open Finset CHShen OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

theorem small_sink (hl : ∀ x, ¬G.Adj x x) {g : ℕ} (hn : Free G (g-1)) (X : Finset V)
    (small : X.card<g) (T : Finset V) (sub : T⊆X) (ne : T.Nonempty) :
    ∃ x∈T, ∀ y∈T, ¬G.Adj x y := by
  classical
  by_contra! h
  let D : Digraph T := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  letI : Nonempty T := ne.to_subtype
  have pos (x : T) : 1 ≤ outdegree D x := by
    obtain ⟨y,hy,e⟩ := h x x.property
    exact card_pos.mpr ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨t,ht,ct⟩ := cycle_of_min_outdegree_pos D (fun x => hl x.val) pos
  have bound := card_le_card sub
  have sz : Fintype.card T=T.card := Fintype.card_coe _
  exact free_hom Subtype.val (fun _ _ e => e) hl hn ⟨t,by omega,ct⟩

theorem short_chord (hl : ∀ x, ¬G.Adj x x) {g : ℕ} (hg : 2 ≤ g)
    (c : Fin g → V) (ce : ∀ j, G.Adj (c j) (c (finRotate g j)))
    (minimal : ∀ t, HasDirectedCycleOfLength G t → g≤t) (j : Fin g) :
    (univ.filter (fun i => G.Adj (c j) (c i))).card ≤ 1 := by
  have sub : univ.filter (fun i => G.Adj (c j) (c i)) ⊆ {finRotate g j} := by
    intro i hi
    exact mem_singleton.mpr (OMA.CHChord.shortest_cycle_only_successor G hl g hg c ce minimal (mem_filter.mp hi).2)
  exact (card_le_card sub).trans (by simp)

theorem narrow_cycle {g : ℕ} (c : Fin g → V) (ci : Function.Injective c)
    (chord : ∀ j, (univ.filter (fun i => G.Adj (c j) (c i))).card ≤ 1)
    (U : Finset V) (size : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x) :
    g+5 ≤ Fintype.card V := by
  classical
  let C := univ.image c
  have sz : C.card=g := by simp [C,card_image_of_injective _ ci]
  by_contra! small
  have cap : Cᶜ.card < 5 := by rw [card_compl,sz]; omega
  have dis : Disjoint U C := by
    refine Finset.disjoint_left.mpr ?_
    intro x ux cx
    obtain ⟨j,_,rfl⟩ := mem_image.mp cx
    have h := heavy (c j) ux
    have de : outdegree G (c j)=(C.filter (G.Adj (c j))).card+(Cᶜ.filter (G.Adj (c j))).card := by
      rw [←card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h h' => (mem_compl.mp (mem_filter.mp h').1) (mem_filter.mp h).1)),←filter_union,union_compl]
      rfl
    have v := chord j
    have f := label_filter c ci (G.Adj (c j))
    have q := card_le_card (filter_subset (G.Adj (c j)) Cᶜ)
    change (C.filter (G.Adj (c j))).card=_ at f
    omega
  have sub : U⊆Cᶜ := fun x hx => mem_compl.mpr (Finset.disjoint_left.mp dis hx)
  have := card_le_card sub
  omega

theorem no_seven_motif [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (hn : Free G 6)
    {δ : ℕ} (case : (Fintype.card V=12 ∧ δ=1) ∨ (Fintype.card V=13 ∧ δ=2))
    (low : ∀ x, δ ≤ outdegree G x)
    (U : Finset V) (size : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x) : False := by
  classical
  have positive : 1 ≤ δ := by rcases case with a|b <;> omega
  obtain ⟨t,_,ct⟩ := cycle_of_min_outdegree_pos G hl (fun x => positive.trans (low x))
  have existsCycle : ∃ t, HasDirectedCycleOfLength G t := ⟨t,ct⟩
  let g := Nat.find existsCycle
  have spec : HasDirectedCycleOfLength G g := Nat.find_spec existsCycle
  obtain ⟨hg,c,ci,ce⟩ := spec
  have minimal (t) (ht : HasDirectedCycleOfLength G t) : g≤t := Nat.find_min' existsCycle ht
  have ch := short_chord G hl hg c ce minimal
  have narrow := narrow_cycle G c ci ch U size heavy
  have big : 7 ≤ g := by
    by_contra! small
    exact hn ⟨g,by omega,hg,c,ci,ce⟩
  have le : g≤7 := by
    rcases case with a|b
    · omega
    · obtain ⟨t',bt,ct'⟩ := shen_cycle G 2 7 (by decide) (by decide) (by omega) hl (by simpa [b.2] using low)
      exact (minimal _ ct').trans bt
  have eq : g=7 := by omega
  revert c
  rw [eq]
  intro c ci ce ch
  let X := (univ.image c)ᶜ
  have sz : X.card=Fintype.card V-7 := by simp [X,card_compl,card_image_of_injective _ ci]
  have small : X.card<7 := by rcases case with a|b <;> omega
  have edge (i : Fin 7) : G.Adj (c i) (c (jump i 1)) := by
    have rot : jump i 1=finRotate 7 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
    rw [rot]
    exact ce i
  rcases case with ⟨n,rfl⟩|⟨n,rfl⟩
  · obtain ⟨f,fi,part,order⟩ := ordered_labels G.Adj X hl 5 (by omega) (small_sink G hl hn X small)
    exact cycle_obstruction G c f ci fi part edge ch hl hn low U size heavy table.2.1 expand_short.2 order
  · obtain ⟨f,fi,part,order⟩ := ordered_labels G.Adj X hl 6 (by omega) (small_sink G hl hn X small)
    exact cycle_obstruction G c f ci fi part edge ch hl hn low U size heavy table.2.2 expand_short.2 order

end CHProfile
namespace CHProfile
open Finset CHShen OMA.S_opg_caccetta_haggkvist_conjecture
theorem projected_six {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (K : ℕ) (hl : ∀ x, ¬G.Adj x x)
    (degrees : ∀ x, 6 ≤ outdegree G x) (hn : Free G K) (v : V) (hj : 3 ≤ K)
    (few : (layer G v 3).card<6) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (Q : Digraph W) (_ : DecidableRel Q.Adj),
    (∀ x, ¬Q.Adj x x) ∧ Free Q K ∧ Fintype.card W+1=(ball G v 2).card ∧
    (∀ x, 6-(layer G v 3).card ≤ outdegree Q x) ∧
    ∃ U : Finset W, U.card=6 ∧ ∀ x∈U, 6 ≤ outdegree Q x := by
  classical
  let j := 1
  let r := 6
  have hr : 1 ≤ r := by decide
  let B := ball G v (j+1)
  let S := B.erase v
  let L := layer G v (j+1)
  let E := layer G v (j+2)
  let Q : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel Q.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  have eqB : (ball G v (j+2)).card = B.card + E.card := card_ball_succ G v (j+1)
  have hvB : v ∈ B := self_mem_ball G v (j+1)
  have cardS : S.card+1=B.card := card_erase_add_one hvB
  have Lsub : L ⊆ S := by
    intro x hx
    apply mem_erase.mpr
    exact ⟨fun h => disjoint_left.mp (disjoint_ball_layer G v j) (self_mem_ball G v j) (show v ∈ L by simpa only [← h] using (show x ∈ L from hx)),mem_union_right _ hx⟩
  have neS : Nonempty S := by
    obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (degrees v))
    have vw : G.Adj v w := (mem_filter.mp hw).2
    exact ⟨⟨w,mem_erase.mpr ⟨fun e => hl v (e ▸ vw), ball_mono G v (by omega : 1 ≤ j+1)
      (adj_mem_ball_succ G v 0 (mem_singleton_self v) vw)⟩⟩⟩
  letI := neS
  have small : E.card < r := few
  have bounds (x : S) : outdegree G x.1 ≤ outdegree Q x + (if x.val ∈ L then E.card else 0) := by
    have fx := (mem_erase.mp x.property).2
    have away {y} (hxy : G.Adj x.val y) : y ≠ v := by
      intro e
      exact not_adj_root_of_mem_ball G hl hn v (by omega : j+1 < K) fx (e ▸ hxy)
    by_cases front : x.val ∈ L
    · rw [if_pos front]
      apply outdegree_le_induced_add_outside G S E x
      intro y xy
      have hy := adj_mem_ball_succ G v (j+1) fx xy
      rcases mem_union.mp hy with inside | external
      · exact Or.inl (mem_erase.mpr ⟨away xy,inside⟩)
      · exact Or.inr external
    · rw [if_neg front,add_zero]
      apply le_of_eq
      apply Eq.symm
      apply outdegree_induced_eq_of_subset G S x
      intro y xy
      have xi : x.val ∈ ball G v j := (mem_union.mp fx).resolve_right front
      exact mem_erase.mpr ⟨away xy,adj_mem_ball_succ G v j xi xy⟩
  have smallDegree (x : S) : 6-E.card ≤ outdegree Q x := by
    have h := bounds x
    have d := degrees x.val
    split at h <;> omega
  let U := univ.filter (fun x : S => x.val ∉ L)
  have usz : 6 ≤ U.card := by
    let F := univ.filter (fun x : S => x.val∈L)
    have eq : U=Fᶜ := by ext x; simp [U,F]
    rw [eq,card_compl,Fintype.card_coe]
    have fl : F.card ≤ L.card := by
      apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e => Subtype.ext e)
      exact fun x hx => (mem_filter.mp hx).2
    have step := card_ball_succ G v 1
    have one := card_ball_succ G v 0
    have z : (ball G v 0).card=1 := card_singleton v
    change (ball G v 1).card=(ball G v 0).card+(layer G v 1).card at one
    have first := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
    change (layer G v 1).card=outdegree G v at first
    change (ball G v 2).card=(ball G v 1).card+L.card at step
    change S.card+1=(ball G v 2).card at cardS
    have := degrees v
    omega
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq usz
  refine ⟨S,inferInstance,neS,Q,inferInstance,fun x => hl x.val,free_hom Subtype.val (fun _ _ e => e) hl hn,?_,smallDegree,T,sz,?_⟩
  · simpa only [Fintype.card_coe] using cardS
  · intro x hx
    have off := (mem_filter.mp (sub hx)).2
    have b := bounds x
    rw [if_neg off,add_zero] at b
    exact (degrees _).trans b

theorem first_at_seven {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x)
    (hd : ∀ x, 6 ≤ outdegree G x) (hn : Free G 6) (v : V) : 13 ≤ (ball G v 2).card := by
  classical
  let A := layer G v 1
  let Z := layer G v 2
  have ac : A.card=outdegree G v := congrArg Finset.card (layer_one_eq_outNeighbors G hl v)
  have step : (ball G v 2).card=(ball G v 1).card+Z.card := card_ball_succ G v 1
  have first : (ball G v 1).card=1+A.card := by
    have eq := card_ball_succ G v 0
    change _=({v}:Finset V).card+A.card at eq
    simpa using eq
  by_contra! small
  have lb := hd v
  let D : Digraph A := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  letI : Nonempty A := (card_pos.mp (by omega : 0<A.card)).to_subtype
  have free : Free D 6 := free_hom Subtype.val (fun _ _ e => e) hl hn
  have sz : Fintype.card A=A.card := Fintype.card_coe _
  have bounds (x : A) : 6 ≤ outdegree D x+Z.card := by
    have inside : x.val∈ball G v 1 := mem_union_right _ x.property
    apply (hd x.val).trans (outdegree_le_induced_add_outside G A Z x _)
    intro y xy
    rcases mem_union.mp (adj_mem_ball_succ G v 1 inside xy) with early|late
    · rcases mem_union.mp early with root|a
      · have eq := mem_singleton.mp root; subst y
        exact False.elim (not_adj_root_of_mem_ball G hl hn v (by decide : 1+1≤6) inside xy)
      · exact Or.inl a
    · exact Or.inr late
  by_cases six : A.card=6
  · exact free (shen_cycle D 1 6 (by decide) (by decide) (by omega) (fun x => hl x.val) (fun x => by have := bounds x; omega))
  · exact free (shen_cycle D 2 6 (by decide) (by decide) (by omega) (fun x => hl x.val) (fun x => by have := bounds x; omega))

theorem six_radius_three {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x)
    (hd : ∀ x, 6 ≤ outdegree G x) (hn : Free G 6) (v : V) : 19 ≤ (ball G v 3).card := by
  classical
  have base := first_at_seven G hl hd hn v
  by_contra! bad
  have next : (ball G v 3).card=(ball G v 2).card+(layer G v 3).card := card_ball_succ G v 2
  have few : (layer G v 3).card<6 := by omega
  obtain ⟨W,wt,ne,Q,qd,ql,qn,sz,deg,U,usize,uh⟩ := projected_six G 6 hl hd hn v (by decide) few
  letI := wt
  letI := ne
  letI := qd
  by_cases two : (ball G v 2).card≤14
  · rcases (by omega : (ball G v 2).card=13 ∨ (ball G v 2).card=14) with e|e
    · apply no_seven_motif Q ql qn (δ:=1) (Or.inl ⟨by omega,rfl⟩) _ U usize uh
      intro x; have := deg x; omega
    · apply no_seven_motif Q ql qn (δ:=2) (Or.inr ⟨by omega,rfl⟩) _ U usize uh
      intro x; have := deg x; omega
  · apply qn
    apply shen_cycle Q 3 6 (by decide) (by decide) (by omega) ql
    intro x; have := deg x; omega

theorem six_36 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 6 ≤ outdegree G x) (small : Fintype.card V ≤ 36) :
    ∃ t ≤ 6, HasDirectedCycleOfLength G t := by
  classical
  by_contra hn
  have h := balls_count G (by decide : 3+3≤6) hl hn (six_radius_three G hl hd hn) (six_radius_three G hl hd hn)
  omega
end CHProfile
namespace CHProfile
open Finset CHShen OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 2000000 in
theorem five_table : impossible 6 5 1 := by decide +kernel

theorem no_eleven_motif [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5)
    (n : Fintype.card V=11) (low : ∀ x, 1 ≤ outdegree G x)
    (U : Finset V) (size : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x) : False := by
  classical
  obtain ⟨t,_,ct⟩ := cycle_of_min_outdegree_pos G hl low
  have has : ∃ t, HasDirectedCycleOfLength G t := ⟨t,ct⟩
  let g := Nat.find has
  obtain ⟨hg,c,ci,ce⟩ := Nat.find_spec has
  have minimal (t) (ht : HasDirectedCycleOfLength G t) : g≤t := Nat.find_min' has ht
  have ch := short_chord G hl hg c ce minimal
  have narrow := narrow_cycle G c ci ch U size heavy
  have big : 6 ≤ g := by
    by_contra! small
    exact hn ⟨g,by omega,hg,c,ci,ce⟩
  have eq : g=6 := by omega
  have cc : HasDirectedCycleOfLength G 6 := eq ▸ (show HasDirectedCycleOfLength G g from ⟨hg,c,ci,ce⟩)
  obtain ⟨hg,c,ci,ce⟩ := cc
  have ch := short_chord G hl hg c ce (fun t ht => eq ▸ minimal t ht)
  let X := (univ.image c)ᶜ
  have sz : X.card=5 := by simp [X,card_compl,n,card_image_of_injective _ ci]
  have small : X.card<6 := by omega
  have edge (i : Fin 6) : G.Adj (c i) (c (jump i 1)) := by
    have rot : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
    rw [rot]; exact ce i
  obtain ⟨f,fi,part,order⟩ := ordered_labels G.Adj X hl 5 sz (small_sink G hl hn X small)
  exact cycle_obstruction G c f ci fi part edge ch hl hn low U size heavy five_table expand_short.1 order

theorem double_cycle_split (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5)
    (c f : Fin 6 → V) (ci : Function.Injective c) (fi : Function.Injective f)
    (part : univ.image f=(univ.image c)ᶜ)
    (ce : ∀ i, G.Adj (c i) (c (finRotate 6 i))) (fe : ∀ i, G.Adj (f i) (f (finRotate 6 i)))
    (U : Finset V) (sz : U.card=6) (high : ∀ x∈U, 6 ≤ outdegree G x) :
    (univ.image c=U ∨ univ.image f=U) ∧
    (∀ x, 2 ≤ outdegree G x) → False := by
  classical
  intro ⟨sides,low⟩
  have minl (t : ℕ) (ct : HasDirectedCycleOfLength G t) : 6≤t := by
    by_contra! h
    exact hn ⟨t,by omega,ct⟩
  have cut (a b : Fin 6 → V) (ai : Function.Injective a) (bi : Function.Injective b)
      (P : univ.image b=(univ.image a)ᶜ)
      (ae : ∀ i, G.Adj (a i) (a (finRotate 6 i))) (be : ∀ i, G.Adj (b i) (b (finRotate 6 i)))
      (same : univ.image a=U) : False := by
    have edge (i : Fin 6) : G.Adj (b i) (b (jump i 1)) := by
      have e : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [e]; exact be i
    have none (i j : Fin 6) : ¬G.Adj (b j) (a i) := by
      have h := high (a i) (same ▸ mem_image_of_mem a (mem_univ i))
      have partition := label_partition a b ai bi P (G.Adj (a i))
      change outdegree G (a i)=_ at partition
      have one := short_chord G hl (by decide : 2≤6) a ae minl i
      have caps := attachment G b edge expand_short.1 hl hn (a i)
      change _=0 ∨ (univ.filter (fun z => G.Adj (a i) (b z))).card=0 ∨ _ at caps
      unfold incoming outgoing at caps
      intro arc
      have pos := card_pos.mpr (show (univ.filter (fun z => G.Adj (b z) (a i))).Nonempty from ⟨j,mem_filter.mpr ⟨mem_univ _,arc⟩⟩)
      omega
    let j : Fin 6 := 0
    have p := label_partition a b ai bi P (G.Adj (b j))
    change outdegree G (b j)=_ at p
    have zero : univ.filter (fun i => G.Adj (b j) (a i))=∅ := by ext i; simp [none]
    rw [zero,card_empty,zero_add] at p
    have one := short_chord G hl (by decide : 2≤6) b be minl j
    have d := low (b j)
    omega
  rcases sides with h|h
  · exact cut c f ci fi part ce fe h
  · exact cut f c fi ci (by rw [part,compl_compl]) fe ce h

theorem double_heavy (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5)
    (c f : Fin 6 → V) (ci : Function.Injective c) (fi : Function.Injective f)
    (part : univ.image f=(univ.image c)ᶜ)
    (ce : ∀ i, G.Adj (c i) (c (finRotate 6 i))) (fe : ∀ i, G.Adj (f i) (f (finRotate 6 i)))
    (U : Finset V) (sz : U.card=6) (high : ∀ x∈U, 6 ≤ outdegree G x) :
    univ.image c=U ∨ univ.image f=U := by
  classical
  have minl (t : ℕ) (ct : HasDirectedCycleOfLength G t) : 6≤t := by
    by_contra! h; exact hn ⟨t,by omega,ct⟩
  have reverse : univ.image c=(univ.image f)ᶜ := by rw [part,compl_compl]
  let C (a : Fin 6 → V) := univ.filter (fun i => a i∈U)
  have covers (a b : Fin 6 → V) (ai : Function.Injective a) (bi : Function.Injective b)
      (P : univ.image b=(univ.image a)ᶜ)
      (ae : ∀ i, G.Adj (a i) (a (finRotate 6 i))) (be : ∀ i, G.Adj (b i) (b (finRotate 6 i)))
      (h : (C a).Nonempty) : (C b).card≤1 := by
    obtain ⟨i,hi⟩ := h
    have E (i : Fin 6) : G.Adj (a i) (a (jump i 1)) := by
      have eq : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [eq]; exact ae i
    have cap (i) : outdegree G (a i) ≤ 1 + (univ.filter (fun j => G.Adj (a i) (b j))).card := by
      have p := label_partition a b ai bi P (G.Adj (a i))
      change outdegree G (a i)=_ at p
      have q := short_chord G hl (by decide : 2≤6) a ae minl i
      omega
    have sub : univ.filter (fun j => G.Adj (a i) (b j)) ⊆ (C b)ᶜ := by
      intro j hj
      apply mem_compl.mpr
      intro hbj
      have deg := high _ (mem_filter.mp hbj).2
      have p := label_partition a b ai bi P (G.Adj (b j))
      change outdegree G (b j)=_ at p
      have q := short_chord G hl (by decide : 2≤6) b be minl j
      have m := attachment G a E expand_short.1 hl hn (b j)
      unfold incoming outgoing at m
      have pos := card_pos.mpr (show (univ.filter (fun z => G.Adj (a z) (b j))).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩⟩)
      omega
    have card := card_le_card sub
    rw [card_compl,Fintype.card_fin] at card
    have q := cap i
    have h := high _ (mem_filter.mp hi).2
    have lim : (C b).card≤6 := by simpa using card_le_univ (C b)
    omega
  have total := label_partition c f ci fi part (fun x => x∈U)
  have six : (C c).card+(C f).card=6 := by simpa [C,←total] using sz
  have full (a : Fin 6 → V) (ai : Function.Injective a) (eq : (C a).card=6) : univ.image a=U := by
    have all : C a=univ := eq_univ_of_card _ (by simpa using eq)
    apply eq_of_subset_of_card_le _ (by simp [sz,card_image_of_injective _ ai])
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (show i∈C a from all ▸ mem_univ i)).2
  by_cases zero : (C c).card=0
  · exact Or.inr (full f fi (by omega))
  by_cases zero' : (C f).card=0
  · exact Or.inl (full c ci (by omega))
  have cc := covers c f ci fi part ce fe (card_pos.mp (by omega))
  have ff := covers f c fi ci reverse fe ce (card_pos.mp (by omega))
  omega

theorem sinks_or_cycle (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5) (X : Finset V) (sz : X.card=6) :
    (∀ T : Finset V, T ⊆ X → T.Nonempty → ∃ x∈T, ∀ y∈T, ¬G.Adj x y) ∨
    ∃ f : Fin 6 → V, Function.Injective f ∧ univ.image f=X ∧ ∀ i, G.Adj (f i) (f (finRotate 6 i)) := by
  classical
  by_cases h : ∀ T : Finset V, T ⊆ X → T.Nonempty → ∃ x∈T, ∀ y∈T, ¬G.Adj x y
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨T,sub,ne,h⟩ := h
  let D : Digraph T := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  letI : Nonempty T := ne.to_subtype
  have pos (x : T) : 1 ≤ outdegree D x := by
    obtain ⟨y,hy,e⟩ := h x x.property
    exact card_pos.mpr ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨t,le,ct⟩ := cycle_of_min_outdegree_pos D (fun x => hl x.val) pos
  have free : Free D 5 := free_hom Subtype.val (fun _ _ e => e) hl hn
  have big : 6≤t := by by_contra! sm; exact free ⟨t,by omega,ct⟩
  rw [Fintype.card_coe] at le
  have lim := card_le_card sub
  have eq : t=6 := by omega
  subst t
  obtain ⟨_,f,fi,fe⟩ := ct
  let b (i : Fin 6) : V := (f i).val
  have inj : Function.Injective b := Subtype.val_injective.comp fi
  refine ⟨b,inj,eq_of_subset_of_card_le ?_ ?_,fe⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact sub (f i).property
  · simp [card_image_of_injective _ inj,sz]

theorem no_twelve_motif [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5)
    (n : Fintype.card V=12) (low : ∀ x, 2 ≤ outdegree G x)
    (U : Finset V) (size : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x) : False := by
  classical
  obtain ⟨t,le,ct⟩ := shen_cycle G 2 6 (by decide) (by decide) (by omega) hl low
  have eq : t=6 := by by_contra! h; exact hn ⟨t,by omega,ct⟩
  subst t
  obtain ⟨hg,c,ci,ce⟩ := ct
  have minl (t : ℕ) (ct : HasDirectedCycleOfLength G t) : 6≤t := by
    by_contra! h; exact hn ⟨t,by omega,ct⟩
  have ch := short_chord G hl hg c ce minl
  let X := (univ.image c)ᶜ
  have sz : X.card=6 := by simp [X,card_compl,n,card_image_of_injective _ ci]
  rcases sinks_or_cycle G hl hn X sz with sinks|⟨f,fi,part,fe⟩
  · have edge (i : Fin 6) : G.Adj (c i) (c (jump i 1)) := by
      have eq : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [eq]; exact ce i
    obtain ⟨f,fi,part,order⟩ := ordered_labels G.Adj X hl 6 sz sinks
    exact cycle_obstruction G c f ci fi part edge ch hl hn low U size heavy table.1 expand_short.1 order
  · exact double_cycle_split G hl hn c f ci fi part ce fe U size heavy
      ⟨double_heavy G hl hn c f ci fi part ce fe U size heavy,low⟩

end CHProfile
namespace CHProfile
open Finset CHShen OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators
theorem sum_two_radii {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) :
    (∑ v, ((ball G v a).card+(ball G v b).card)) ≤ Fintype.card V*(Fintype.card V+1) := by
  classical
  let I (v : V) := univ.filter (fun x => v∈ball G x b)
  have cap (v : V) : (ball G v a).card+(I v).card ≤ Fintype.card V+1 := by
    have isub : ball G v a ∩ I v ⊆ {v} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 (mem_filter.mp (mem_inter.mp hx).2).2)
    have i := card_le_card isub
    have u := card_le_univ (ball G v a ∪ I v)
    have c := card_union_add_card_inter (ball G v a) (I v)
    simp only [card_singleton] at i
    omega
  have transpose : (∑ v, (I v).card)=∑ x, (ball G x b).card := by
    simp only [I,card_filter]
    rw [sum_comm]
    congr 1
    funext x
    rw [←card_filter]
    simp
  have bound := sum_le_sum (s:=(univ:Finset V)) (fun v _ => cap v)
  simpa [sum_add_distrib,transpose] using bound

theorem order29 {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x)
    (hd : ∀ x, 6 ≤ outdegree G x) (small : Fintype.card V≤29) :
    ∃ t ≤ 5, HasDirectedCycleOfLength G t := by
  classical
  by_contra hn
  choose S sub card using fun x => exists_subset_card_eq (hd x)
  let D : Digraph V := ⟨fun x y => y∈S x⟩
  letI : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (y∈S x))
  have arc (x y : V) (e : D.Adj x y) : G.Adj x y := (mem_filter.mp (sub x e)).2
  have reg (x : V) : outdegree D x=6 := by simpa [outdegree,D] using card x
  have low (x : V) : 6≤outdegree D x := (reg x).ge
  have loop (x : V) (e : D.Adj x x) : False := hl x (arc _ _ e)
  have free : Free D 5 := free_hom id arc hl hn
  have free3 : Free D 3 := fun ⟨t,ht,c⟩ => free ⟨t,by omega,c⟩
  obtain ⟨all,w,good⟩ := six_balls D 6 (by decide) (by decide) loop reg free3
  have row (v : V) : 30+(if 13 ≤ (ball D v 2).card then 1 else 0) ≤ (ball D v 2).card+(ball D v 3).card := by
    have b := all v
    change 12 ≤ (ball D v 2).card at b
    have next : (ball D v 3).card=(ball D v 2).card+(layer D v 3).card := card_ball_succ D v 2
    by_contra! smallRow
    have short : (layer D v 3).card<6 := by split at smallRow <;> omega
    obtain ⟨W,wt,ne,Q,qd,ql,qn,sz,deg,U,us,uh⟩ := projected_six D 5 loop low free v (by decide) short
    letI := wt
    letI := ne
    letI := qd
    by_cases b12 : (ball D v 2).card=12
    · apply no_eleven_motif Q ql qn (by omega) _ U us uh
      intro x; have := deg x; omega
    by_cases b13 : (ball D v 2).card=13
    · apply no_twelve_motif Q ql qn (by omega) _ U us uh
      intro x; have := deg x; rw [if_pos (by omega)] at smallRow; omega
    · apply qn
      rw [if_pos (by omega)] at smallRow
      apply shen_cycle Q 3 5 (by decide) (by decide) (by omega) ql
      intro x; have := deg x; omega
  have budget := sum_two_radii D (by decide : 2+3≤5) loop free
  have bound := sum_le_sum (s:=(univ:Finset V)) (fun v _ => row v)
  have one : 1 ≤ ∑ v : V, (if 13≤(ball D v 2).card then 1 else 0) := by
    have term := single_le_sum (s:=(univ:Finset V)) (f:=fun v => if 13≤(ball D v 2).card then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ w)
    simpa only [if_pos good] using term
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at bound
  rw [sum_add_distrib] at budget
  have cap := Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V+1≤30 by omega)
  omega
end CHProfile

namespace CHGeom
open Finset CHShen CHProfile OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open scoped BigOperators

theorem expand_five : expansion 5 := by decide +kernel

theorem three_steps (I : Finset (Fin 5)) (small : I.card≤2) (j : Fin 5) :
    ∃ h : Fin 3, jump j h.val ∉ I := by
  revert I j
  decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
theorem singleton_rows [Nonempty V] (sz : Fintype.card V=6) (hl : ∀ x, ¬G.Adj x x)
    (hn : Free G 4) (pos : ∀ x, 1≤outdegree G x) :
    4 ≤ (univ.filter (fun x => outdegree G x≤1)).card ∧
    ∀ x, ∃ y∈ball G x 2, outdegree G y≤1 := by
  classical
  obtain ⟨t,le,ct⟩ := cycle_of_min_outdegree_pos G hl pos
  have has : ∃ t, HasDirectedCycleOfLength G t := ⟨t,ct⟩
  let g := Nat.find has
  have spec : HasDirectedCycleOfLength G g := Nat.find_spec has
  have minl (t) (h : HasDirectedCycleOfLength G t) : g≤t := Nat.find_min' has h
  have up := minl _ ct
  have lo : 5≤g := by by_contra! sm; exact hn ⟨g,by omega,spec⟩
  have chord {n : ℕ} (eq : g=n) (c : Fin n → V) (h : 2≤n) (ce : ∀ j, G.Adj (c j) (c (finRotate n j))) (j : Fin n) :
      (univ.filter (fun i => G.Adj (c j) (c i))).card≤1 := by
    have inc : univ.filter (fun i => G.Adj (c j) (c i)) ⊆ {finRotate n j} := by
      intro i hi
      exact mem_singleton.mpr (OMA.CHChord.shortest_cycle_only_successor G hl n h c ce (fun t ht => eq ▸ minl t ht) (mem_filter.mp hi).2)
    exact (card_le_card inc).trans (by simp)
  rcases (by omega : g=6 ∨ g=5) with six|five
  · obtain ⟨h,c,ci,ce⟩ := (six ▸ spec : HasDirectedCycleOfLength G 6)
    have full : univ.image c=univ := eq_univ_of_card _ (by simp [card_image_of_injective _ ci,sz])
    have all (u : V) : outdegree G u≤1 := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp (show u∈univ.image c from full ▸ mem_univ u)
      have p := label_filter c ci (G.Adj (c j))
      rw [full] at p
      exact p.trans_le (chord six c h ce j)
    exact ⟨by simp [all,sz],fun x => ⟨x,self_mem_ball G x 2,all x⟩⟩
  · obtain ⟨h,c,ci,ce⟩ := (five ▸ spec : HasDirectedCycleOfLength G 5)
    let A := univ.image c
    have ac : Aᶜ.card=1 := by simp [A,card_compl,card_image_of_injective _ ci,sz]
    obtain ⟨x,single⟩ := card_eq_one.mp ac
    let f (_ : Fin 1) := x
    have fi : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    have part : univ.image f=Aᶜ := by simp [f,single]
    let I := incoming G c x
    let O := outgoing G c x
    have p (v) := label_partition c f ci fi part (G.Adj v)
    have out : outdegree G x=O.card := by simpa [O,outgoing,f,hl x,outdegree] using p x
    have non : 0<O.card := by have := pos x; omega
    have edge (i : Fin 5) : G.Adj (c i) (c (jump i 1)) := by
      have eq : jump i 1=finRotate 5 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [eq]; exact ce i
    have mx := attachment G c edge expand_five hl hn x
    change I.card=0 ∨ O.card=0 ∨ I.card+O.card≤3 at mx
    have ic : I.card≤2 := by omega
    have one (i : Fin 5) (hi : i∉I) : outdegree G (c i)≤1 := by
      have no : ¬G.Adj (c i) x := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
      have b := p (c i)
      simp only [f,no,filter_false,card_empty,add_zero] at b
      exact b.trans_le (chord five c h ce i)
    have incr : Iᶜ⊆univ.filter (fun j => outdegree G (c j)≤1) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,one j (mem_compl.mp hj)⟩
    have lower := card_le_card incr
    rw [card_compl,Fintype.card_fin] at lower
    constructor
    · have cnt := label_partition c f ci fi part (fun v => outdegree G v≤1)
      by_cases low : outdegree G x≤1
      · simp [f,low] at cnt; omega
      · have more : 2≤O.card := by omega
        omega
    · intro v
      by_cases inside : v∈A
      · obtain ⟨j,_,rfl⟩ := mem_image.mp inside
        obtain ⟨n,notI⟩ := three_steps I ic j
        exact ⟨_,ball_mono G _ (by have := n.isLt; omega : n.val≤2) (along G c edge j n.val),one _ notI⟩
      · have xv : v=x := mem_singleton.mp (single ▸ mem_compl.mpr inside)
        subst v
        obtain ⟨j,hj⟩ := card_pos.mp non
        have arc : G.Adj x (c j) := (mem_filter.mp hj).2
        have no : j∉I := fun hi => not_adj_root_of_mem_ball G hl hn x (by decide : 1+1≤4)
          (adj_mem_ball_succ G x 0 (self_mem_ball G x 0) arc) (mem_filter.mp hi).2
        exact ⟨c j,ball_mono G _ (by decide : 1≤2) (adj_mem_ball_succ G x 0 (self_mem_ball G x 0) arc),one j no⟩
end
end CHGeom

namespace CHOrder24
open Finset CHShen CHProfile CHGeom OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
def eps (v : V) := (ball G v 2).card-12
def T := univ.filter (fun v => eps G v=0)
def H := univ.filter (fun v => 2≤eps G v)

theorem global_count (sz : Fintype.card V=24) (hl : ∀ x, ¬G.Adj x x) (hn : Free G 4)
    (base : ∀ x, 12≤(ball G x 2).card) :
    (∑ x,eps G x)≤12 ∧
    ((∀ x∈T G, 4 ≤ ((H G).filter (G.Adj x)).card) → False) := by
  classical
  have cap := sum_two_radii G (by decide : 2+2≤4) hl hn
  have er (v : V) : (ball G v 2).card=12+eps G v := by have := base v; dsimp [eps]; omega
  simp only [er,sum_add_distrib,sum_const,card_univ,sz,smul_eq_mul] at cap
  have E : (∑ x,eps G x)≤12 := by omega
  refine ⟨E,?_⟩
  intro rows
  have charge (x) : (if x∈(T G)ᶜ then 1 else 0)+(if x∈H G then 1 else 0)≤eps G x := by
    by_cases l : eps G x=0 <;> by_cases h : 2≤eps G x <;> simp [T,H,l,h] <;> omega
  have count := sum_le_sum (s:=(univ:Finset V)) (fun x _ => charge x)
  simp only [sum_add_distrib,←card_filter,filter_mem_eq_inter,univ_inter,card_compl,sz] at count
  have Hsub : H G⊆(T G)ᶜ := by
    intro x h
    exact mem_compl.mpr (fun t => by have := (mem_filter.mp h).2; have := (mem_filter.mp t).2; omega)
  have sizes := card_le_card Hsub
  rw [card_compl,sz] at sizes
  have tc : (T G).card≤24 := by simpa [sz] using card_le_univ (T G)
  have inc (y : V) (hy : y∈H G) : ((T G).filter (fun x => G.Adj x y)).card≤10 := by
    have val : 2≤eps G y := (mem_filter.mp hy).2
    have dis : Disjoint (ball G y 2) ((T G).filter (fun x => G.Adj x y)) :=
      disjoint_left.mpr (fun _ a b => not_adj_root_of_mem_ball G hl hn y (by decide : 2+1≤4) a (mem_filter.mp b).2)
    have cc := card_le_univ (ball G y 2 ∪ (T G).filter (fun x => G.Adj x y))
    rw [card_union_of_disjoint dis,sz,er] at cc
    omega
  have inv : (∑ x∈T G, ((H G).filter (G.Adj x)).card) =
      ∑ y∈H G, ((T G).filter (fun x => G.Adj x y)).card := by simp only [card_filter]; rw [sum_comm]
  have lop := sum_le_sum rows
  have hip := sum_le_sum inc
  rw [inv] at lop
  simp only [sum_const,smul_eq_mul] at lop hip
  omega


def N (x : V) := univ.filter (G.Adj x)
def extN (S : Finset V) := nextLayer G S
theorem mem_extN {S : Finset V} {y : V} : y∈extN G S ↔ y∉S ∧ ∃ x∈S, G.Adj x y := mem_nextLayer G S y
theorem rows_split (S : Finset V) {x : V} (hx : x∈S) {y : V} (arc : G.Adj x y) : y∈S ∨ y∈extN G S := by
  by_cases h : y∈S
  · exact Or.inl h
  · exact Or.inr ((mem_extN G).mpr ⟨h,x,hx,arc⟩)
theorem row_outside (S : Finset V) {x : V} (hx : x∈S) (R : Finset V) (cover : ∀ y, G.Adj x y → y∈S ∨ y∈R)
    (d : (S.filter (G.Adj x)).card ≤ 1) (six : 6≤outdegree G x) (five : R.card=5) :
    ∀ y∈R, G.Adj x y := by
  classical
  have sub : N G x⊆S.filter (G.Adj x) ∪ R.filter (G.Adj x) := by
    intro y hy
    have arc := (mem_filter.mp hy).2
    exact (cover y arc).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨h,arc⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨h,arc⟩))
  have u := card_le_card sub
  have v := card_union_le (S.filter (G.Adj x)) (R.filter (G.Adj x))
  have nsz : (N G x).card=outdegree G x := rfl
  have eq := eq_of_subset_of_card_le (filter_subset (G.Adj x) R) (by omega)
  exact fun y hy => (mem_filter.mp (show y∈R.filter (G.Adj x) from by rw [eq]; exact hy)).2

theorem ball_map {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (f : W → V) (map : ∀ x y, D.Adj x y → G.Adj (f x) (f y)) (x : W) (n : ℕ)
    {y : W} (hy : y∈ball D x n) : f y∈ball G (f x) n := by
  induction n generalizing y with
  | zero => have eq := mem_singleton.mp hy; rw [eq]; exact self_mem_ball G _ 0
  | succ n ih =>
    rcases mem_union.mp hy with early|late
    · exact ball_mono G _ (Nat.le_succ n) (ih early)
    · obtain ⟨_,z,hz,zy⟩ := (mem_nextLayer D _ _).mp late
      exact adj_mem_ball_succ G _ n (ih hz) (map z y zy)

theorem five_interface (S : Finset V) (sz : S.card=5) (hl : ∀ x, ¬G.Adj x x) (hn : Free G 4)
    (six : ∀ x, 6≤outdegree G x) :
    5≤(extN G S).card ∧ ((extN G S).card=5 →
    (∀ x∈S, ∀ y∈extN G S, G.Adj x y) ∧
    ∀ x∈S, ∃ y∈S, y∈ball G x 2 ∧ y∉ball G x 1) := by
  classical
  let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  letI : Nonempty S := (card_pos.mp (by omega : 0<S.card)).to_subtype
  have fs : Fintype.card S=5 := by simp [sz]
  have dl (x : S) : ¬D.Adj x x := hl x.val
  have free : Free D 4 := free_hom Subtype.val (fun _ _ e => e) hl hn
  have deg (x : S) : 6≤outdegree D x+(extN G S).card :=
    (six x.val).trans (outdegree_le_induced_add_outside G S _ x (fun _ xy => rows_split G S x.property xy))
  constructor
  · by_contra! low
    exact free (shen_cycle D 2 4 (by decide) (by decide) (by omega) dl (fun x => by have := deg x; omega))
  intro five
  have pos (x : S) : 1≤outdegree D x := by have := deg x; omega
  obtain ⟨t,up,cy⟩ := OMA.R_opg_caccetta_haggkvist_conjecture_R1.cycle_of_min_outdegree_pos D dl pos
  have eq : t=5 := by by_contra! h; exact free ⟨t,by omega,cy⟩
  subst t
  obtain ⟨ht,c,ci,ce⟩ := cy
  let f (i : Fin 5) : V := (c i).val
  have fi : Function.Injective f := Subtype.val_injective.comp ci
  have all : univ.image f=S := by
    apply eq_of_subset_of_card_le _ (by simp [sz,card_image_of_injective _ fi])
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (c i).property
  have ch (i : Fin 5) : (S.filter (G.Adj (f i))).card≤1 := by
    rw [←all,label_filter f fi]
    apply CHProfile.short_chord D dl ht c ce
    intro t ct; by_contra! h; exact free ⟨t,by omega,ct⟩
  constructor
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (all.symm ▸ hx : x∈univ.image f)
    exact row_outside G S (c i).property _ (fun _ e => rows_split G S (c i).property e) (ch i) (six _) five y hy
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (all.symm ▸ hx : x∈univ.image f)
    let j := finRotate 5 i
    let k := finRotate 5 j
    have first : G.Adj (f i) (f j) := ce i
    have second : G.Adj (f j) (f k) := ce j
    have ijk : i≠k ∧ j≠k := by
      change i≠finRotate 5 (finRotate 5 i) ∧ finRotate 5 i≠finRotate 5 (finRotate 5 i)
      exact (by decide : ∀ j : Fin 5, j≠finRotate 5 (finRotate 5 j) ∧ finRotate 5 j≠finRotate 5 (finRotate 5 j)) i
    refine ⟨f k,(c k).property,adj_mem_ball_succ G _ 1 (adj_mem_ball_succ G _ 0 (self_mem_ball G _ 0) first) second,?_⟩
    intro b
    rcases mem_union.mp b with self|nbr
    · exact ijk.1 ((fi (mem_singleton.mp self)).symm)
    · have nm : f k∈layer G (f i) 1 := nbr
      rw [layer_one_eq_outNeighbors G hl] at nm
      have chord := OMA.CHChord.shortest_cycle_only_successor D dl 5 ht c ce (fun t ct => by by_contra! sm; exact free ⟨t,by omega,ct⟩)
        (i:=i) (j:=k) (mem_filter.mp nm).2
      exact ijk.2 chord.symm

theorem b1_card (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6) (x : V) :
    (ball G x 1).card=7 := by
  have eq := card_ball_succ G x 0
  change (ball G x 1).card=({x}:Finset V).card+(layer G x 1).card at eq
  rw [layer_one_eq_outNeighbors G hl] at eq
  change (ball G x 1).card=({x}:Finset V).card+outdegree G x at eq
  simpa [reg] using eq

theorem more_second (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6) (x : V)
    (X : Finset V) (inside : X⊆ball G x 2) (away : Disjoint X (ball G x 1))
    (y : V) (ey : y∈ball G x 2) (ny : y∉ball G x 1) (yx : y∉X) :
    X.card+8 ≤ (ball G x 2).card := by
  let B := ball G x 1
  have no : y∉X∪B := by simp [B,yx,ny]
  have sub : insert y (X∪B)⊆ball G x 2 := insert_subset ey (union_subset inside (ball_mono G x (by decide)))
  have d := card_le_card sub
  rw [card_insert_of_notMem no,card_union_of_disjoint away,b1_card G hl reg] at d
  omega

theorem next_extra (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6)
    (hn : Free G 4) {x a : V} (xa : G.Adj x a) : ∃ y, G.Adj a y ∧ y∉ball G x 1 := by
  classical
  have diff : x≠a := fun e => hl a (e ▸ xa)
  have xa' := adj_mem_ball_succ G x 0 (self_mem_ball G x 0) xa
  have sub : ({x,a}:Finset V) ⊆ ball G x 1 := insert_subset (self_mem_ball G x 1) (singleton_subset_iff.mpr xa')
  have anti : ¬G.Adj a x := not_adj_root_of_mem_ball G hl hn x (by decide : 1+1≤4) xa'
  by_contra! no
  have inc : N G a⊆ball G x 1 \ {x,a} := by
    intro y hy
    have edge := (mem_filter.mp hy).2
    exact mem_sdiff.mpr ⟨no _ edge, by simp only [mem_insert,mem_singleton]; rintro (rfl|rfl); exact anti edge; exact hl _ edge⟩
  have bound := card_le_card inc
  rw [card_sdiff_of_subset sub,b1_card G hl reg] at bound
  have cardN : (N G a).card=6 := reg a
  simp [diff,cardN] at bound

structure TightData (v : V) (A Z : Finset V) : Prop where
  aSize : A.card=6
  zSize : Z.card=5
  apart : Disjoint A Z
  notA : v∉A
  notZ : v∉Z
  first : ∀ x, x∈A ↔ G.Adj v x
  reach : ∀ z∈Z, ∃ a∈A, G.Adj a z
  cover : ∀ a∈A, ∀ y, G.Adj a y → y∈A ∨ y∈Z
  hitA : ∀ a∈A, ∃ y∈A, G.Adj a y
  hitZ : ∀ a∈A, ∃ y∈Z, G.Adj a y
  complete : 4≤(A.filter (fun a => ∀ z∈Z, G.Adj a z)).card
  back : ∀ z∈Z, ∀ a∈A, ¬G.Adj z a

theorem tight_data (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6) (hn : Free G 4)
    (v : V) (tight : (ball G v 2).card=12) :
    TightData G v (layer G v 1) (layer G v 2) := by
  classical
  let A := layer G v 1
  let Z := layer G v 2
  have ac : A.card=6 := by change (layer G v 1).card=6; rw [layer_one_eq_outNeighbors G hl]; exact reg v
  have b1 := b1_card G hl reg v
  have step : (ball G v 2).card=(ball G v 1).card+Z.card := card_ball_succ G v 1
  have zc : Z.card=5 := by omega
  have a1 : A⊆ball G v 1 := fun _ h => mem_union_right _ h
  have az := (disjoint_ball_layer G v 1).mono_left a1
  have first (x) : x∈A ↔ G.Adj v x := by simp [A,layer_one_eq_outNeighbors G hl]
  have nv : v∉A := fun h => hl v ((first _).mp h)
  have nz : v∉Z := fun h => disjoint_left.mp (disjoint_ball_layer G v 1) (self_mem_ball G v 1) h
  have reach (z) (hz : z∈Z) : ∃ a∈A, G.Adj a z := by
    obtain ⟨nz',a,ha,az'⟩ := (mem_nextLayer G _ _).mp hz
    rcases mem_union.mp ha with root|a'
    · have eq := mem_singleton.mp root; subst a
      exact False.elim (nz' (a1 ((first _).mpr az')))
    · exact ⟨a,a',az'⟩
  have cover (a) (ha : a∈A) (y) (edge : G.Adj a y) : y∈A ∨ y∈Z := by
    have hy := adj_mem_ball_succ G v 1 (a1 ha) edge
    rcases mem_union.mp hy with firstBall|z
    · rcases mem_union.mp firstBall with root|a'
      · have eq := mem_singleton.mp root; subst y
        exact False.elim (not_adj_root_of_mem_ball G hl hn v (by decide : 1+1≤4) (a1 ha) edge)
      · exact Or.inl a'
    · exact Or.inr z
  let D : Digraph A := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  letI : Nonempty A := (card_pos.mp (by omega : 0<A.card)).to_subtype
  have fs : Fintype.card A=6 := by simp [ac]
  have pos (a : A) : 1≤outdegree D a := by
    have d := outdegree_le_induced_add_outside G A Z a (cover _ a.property)
    change outdegree G a.val≤outdegree D a+Z.card at d
    rw [reg] at d
    omega
  have dr (a : A) : outdegree D a=(A.filter (G.Adj a.val)).card := by
    simp only [outdegree,card_filter,D]
    exact sum_coe_sort A (fun y : V => if G.Adj a.val y then (1:ℕ) else 0)
  have hitA (a) (ha : a∈A) : ∃ y∈A,G.Adj a y := by
    obtain ⟨y,hy⟩ := card_pos.mp (pos ⟨a,ha⟩)
    exact ⟨y.val,y.property,(mem_filter.mp hy).2⟩
  have hitZ (a) (ha : a∈A) : ∃ y∈Z,G.Adj a y := by
    by_contra! no
    have sub : N G a⊆A.erase a := by
      intro y hy
      have arc := (mem_filter.mp hy).2
      exact mem_erase.mpr ⟨fun e => hl a (e ▸ arc),(cover a ha y arc).resolve_right (fun z => no y z arc)⟩
    have d := card_le_card sub
    have e := card_erase_add_one ha
    have r : (N G a).card=6 := reg a
    omega
  obtain ⟨many,each⟩ := singleton_rows D fs (fun x => hl x.val) (free_hom Subtype.val (fun _ _ e => e) hl hn) pos
  have complete (a : A) (small : outdegree D a≤1) : ∀ z∈Z, G.Adj a.val z :=
    row_outside G A a.property Z (cover _ a.property) ((dr a) ▸ small) (reg _).ge zc
  refine ⟨ac,zc,az,nv,nz,first,reach,cover,hitA,hitZ,many.trans ?_,?_⟩
  · apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro x hx
    exact mem_filter.mpr ⟨x.property,complete x (mem_filter.mp hx).2⟩
  · intro z hz a ha za
    obtain ⟨b,hb,db⟩ := each ⟨a,ha⟩
    have near := ball_map G D Subtype.val (fun _ _ e => e) (⟨a,ha⟩ : A) 2 hb
    have bz := complete b db z hz
    exact not_adj_root_of_mem_ball G hl hn a (by decide : 3+1≤4) (adj_mem_ball_succ G a 2 near bz) za


theorem tight_rows (sz : Fintype.card V=24) (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6)
    (hn : Free G 4) (budget : (∑ v, eps G v)≤12) (v : V) (A Z : Finset V) (t : TightData G v A Z) :
    4 ≤ ((H G).filter (G.Adj v)).card := by
  classical
  let X := extN G Z
  let Y := extN G X
  have zx : Disjoint Z X := disjoint_left.mpr (fun _ hz hx => ((mem_extN G).mp hx).1 hz)
  have ax : Disjoint A X := by
    refine disjoint_left.mpr ?_
    intro a ha hx
    obtain ⟨_,z,hz,za⟩ := (mem_extN G).mp hx
    exact t.back z hz a ha za
  have xv (x) (hx : x∈X) : ¬G.Adj x v := by
    obtain ⟨_,z,hz,zx'⟩ := (mem_extN G).mp hx
    obtain ⟨a,ha,az⟩ := t.reach z hz
    have a1 := adj_mem_ball_succ G v 0 (self_mem_ball G v 0) ((t.first a).mp ha)
    exact not_adj_root_of_mem_ball G hl hn v (by decide : 3+1≤4) (adj_mem_ball_succ G v 2 (adj_mem_ball_succ G v 1 a1 az) zx')
  have extension (a) (ha : a∈A) (hits : X⊆ball G a 2) : X.card+8≤(ball G a 2).card := by
    obtain ⟨p,hp,ap⟩ := t.hitA a ha
    obtain ⟨y,py,ny⟩ := next_extra G hl reg hn ap
    have ay := adj_mem_ball_succ G a 0 (self_mem_ball G a 0) ap
    have cover : ∀ y∈ball G a 1, y∈A ∨ y∈Z := by
      intro y hy
      rcases mem_union.mp hy with e|e
      · exact Or.inl ((mem_singleton.mp e).symm ▸ ha)
      · change y∈layer G a 1 at e
        rw [layer_one_eq_outNeighbors G hl] at e
        exact t.cover a ha y (mem_filter.mp e).2
    have no (y) (h : y∈A ∨ y∈Z) : y∉X := h.elim (fun ha => disjoint_left.mp ax ha) (fun hz => disjoint_left.mp zx hz)
    exact more_second G hl reg a X hits (disjoint_left.mpr (fun _ hy hy1 => no _ (cover _ hy1) hy))
      y (adj_mem_ball_succ G a 1 ay py) ny (no _ (t.cover p hp y py))
  have interface := five_interface G Z t.zSize hl hn (fun x => (reg x).ge)
  have large : 6≤X.card := by
    by_contra! small
    have xs : X.card=5 := by have h : 5≤X.card := interface.1; omega
    obtain ⟨allZ,secondZ⟩ := interface.2 xs
    have xy : Disjoint X Y := disjoint_left.mpr (fun _ hx hy => ((mem_extN G).mp hy).1 hx)
    have y_away (y) (hy : y∈Y) : y∉Z ∧ y∉A := by
      obtain ⟨_,x,hx,x_y⟩ := (mem_extN G).mp hy
      refine ⟨fun hz => ?_,fun ha => ?_⟩
      · exact not_adj_root_of_mem_ball G hl hn y (by decide : 1+1≤4)
          (adj_mem_ball_succ G y 0 (self_mem_ball G y 0) (allZ y hz x hx)) x_y
      · obtain ⟨z,hz,yz⟩ := t.hitZ y ha
        exact not_adj_root_of_mem_ball G hl hn y (by decide : 2+1≤4)
          (adj_mem_ball_succ G y 1 (adj_mem_ball_succ G y 0 (self_mem_ball G y 0) yz) (allZ z hz x hx)) x_y
    have ai (a) (ha : a∈A) : 1≤eps G a := by
      obtain ⟨z,hz,az⟩ := t.hitZ a ha
      have hit : X⊆ball G a 2 := fun x hx => adj_mem_ball_succ G a 1
        (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) az) (allZ z hz x hx)
      have grow := extension a ha hit
      dsimp [eps]; omega
    have zi (z) (hz : z∈Z) : Y.card+8≤(ball G z 2).card := by
      obtain ⟨p,hp,reach,late⟩ := secondZ z hz
      have hits : Y⊆ball G z 2 := by
        intro y hy
        obtain ⟨_,x,hx,e⟩ := (mem_extN G).mp hy
        exact adj_mem_ball_succ G z 1 (adj_mem_ball_succ G z 0 (self_mem_ball G z 0) (allZ z hz x hx)) e
      have avoid : Disjoint Y (ball G z 1) := by
        refine disjoint_left.mpr ?_
        intro y hy near
        rcases mem_union.mp near with self|nbr
        · exact (y_away y hy).1 ((mem_singleton.mp self).symm ▸ hz)
        · change y∈layer G z 1 at nbr
          rw [layer_one_eq_outNeighbors G hl] at nbr
          exact (rows_split G Z hz (mem_filter.mp nbr).2).elim (y_away y hy).1 (fun xx => disjoint_left.mp xy xx hy)
      exact more_second G hl reg z Y hits avoid p reach late (fun h => (y_away p h).1 hp)
    have iface := five_interface G X xs hl hn (fun x => (reg x).ge)
    have ys : Y.card=5 := by
      have l : 5≤Y.card := iface.1
      by_contra! bad
      have zi' (z) (hz : z∈Z) : 2≤eps G z := by have := zi z hz; dsimp [eps]; omega
      have sa := sum_le_sum ai
      have sb := sum_le_sum zi'
      have joint := sum_le_sum_of_subset_of_nonneg (f:=eps G) (subset_univ (A∪Z)) (fun _ _ _ => Nat.zero_le _)
      rw [sum_union t.apart] at joint
      simp only [sum_const,smul_eq_mul,t.aSize,t.zSize] at sa sb
      omega
    have allX := (iface.2 ys).1
    let R := (A∪Z∪X∪Y)ᶜ
    have dz : Disjoint (A∪Z) X := disjoint_union_left.mpr ⟨ax,zx⟩
    have dy : Disjoint (A∪Z∪X) Y := by
      apply disjoint_left.mpr
      intro y hy yy
      rcases mem_union.mp hy with az'|xx
      · exact (mem_union.mp az').elim (y_away y yy).2 (y_away y yy).1
      · exact disjoint_left.mp xy xx yy
    have rs : R.card=3 := by simp only [R,card_compl,card_union_of_disjoint dy,card_union_of_disjoint dz,card_union_of_disjoint t.apart,sz,t.aSize,t.zSize,xs,ys]
    let D : Digraph Y := ⟨fun a b => G.Adj a.val b.val⟩
    letI : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.val b.val
    letI : Nonempty Y := (card_pos.mp (by omega : 0<Y.card)).to_subtype
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<X.card)
    have deg (y : Y) : 2 ≤ outdegree D y := by
      have cover (w) (edge : G.Adj y.val w) : w∈Y ∨ w∈R := by
        by_cases yy : w∈Y
        · exact Or.inl yy
        right
        apply mem_compl.mpr
        intro h
        rcases mem_union.mp h with early|yw
        · rcases mem_union.mp early with az'|xw
          · rcases mem_union.mp az' with aw|zw
            · obtain ⟨z,hz,wz⟩ := t.hitZ w aw
              have toZ := adj_mem_ball_succ G w 0 (self_mem_ball G w 0) wz
              have toX := adj_mem_ball_succ G w 1 toZ (allZ z hz x hx)
              exact not_adj_root_of_mem_ball G hl hn w (by decide : 3+1≤4) (adj_mem_ball_succ G w 2 toX (allX x hx _ y.property)) edge
            · have toX := adj_mem_ball_succ G w 0 (self_mem_ball G w 0) (allZ w zw x hx)
              exact not_adj_root_of_mem_ball G hl hn w (by decide : 2+1≤4) (adj_mem_ball_succ G w 1 toX (allX x hx _ y.property)) edge
          · exact not_adj_root_of_mem_ball G hl hn w (by decide : 1+1≤4)
              (adj_mem_ball_succ G w 0 (self_mem_ball G w 0) (allX w xw _ y.property)) edge
        · exact yy yw
      have lim := outdegree_le_induced_add_outside G Y R y cover
      change outdegree G y.val≤outdegree D y+R.card at lim
      rw [reg] at lim
      omega
    exact (free_hom Subtype.val (fun _ _ e => e) hl (G:=D) hn) (shen_cycle D 2 4 (by decide) (by decide)
      (by simp [ys]) (fun y => hl y.val) deg)
  apply t.complete.trans
  apply card_le_card
  intro a h
  obtain ⟨ha,all⟩ := mem_filter.mp h
  have hits : X⊆ball G a 2 := by
    intro x hx
    obtain ⟨_,z,hz,edge⟩ := (mem_extN G).mp hx
    exact adj_mem_ball_succ G a 1 (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) (all z hz)) edge
  have grow := extension a ha hits
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by dsimp [eps]; omega⟩,(t.first a).mp ha⟩


theorem order24 {W : Type} [Fintype W] [Nonempty W] (D : Digraph W) [DecidableRel D.Adj]
    (sz : Fintype.card W=24) (hl : ∀ x, ¬D.Adj x x) (hd : ∀ x, 6≤outdegree D x) :
    ∃ t≤4, HasDirectedCycleOfLength D t := by
  classical
  by_contra hn
  choose S sub card using fun x => exists_subset_card_eq (hd x)
  let G : Digraph W := ⟨fun x y => y∈S x⟩
  letI : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (y∈S x))
  have arc (x y : W) (e : G.Adj x y) : D.Adj x y := (mem_filter.mp (sub x e)).2
  have reg (x : W) : outdegree G x=6 := by simpa [outdegree,G] using card x
  have loop (x : W) (e : G.Adj x x) : False := hl x (arc _ _ e)
  have free : Free G 4 := free_hom id arc hl hn
  have base := (six_balls G 6 (by decide) (by decide) loop reg (fun ⟨t,ht,c⟩ => free ⟨t,by omega,c⟩)).1
  obtain ⟨budget,contr⟩ := global_count G sz loop free base
  apply contr
  intro v hv
  have zero : eps G v=0 := (mem_filter.mp hv).2
  have pos := base v
  change 12≤(ball G v 2).card at pos
  have tight : (ball G v 2).card=12 := by dsimp [eps] at zero; omega
  exact tight_rows G sz loop reg free budget v _ _ (tight_data G loop reg free v tight)



end CHOrder24

namespace CHUniform
open Finset CHShen CHProfile OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open scoped BigOperators
theorem ordered_empty (C H : Finset (Fin 6)) (high : C.card+H.card=6)
    (a : Fin 6 → Fin 6 → Prop) [DecidableRel a] (b : Fin 6 → Fin 6 → Prop) [DecidableRel b]
    (e : Fin 6 → Fin 6 → Prop) [DecidableRel e]
    (earlier : ∀ x y, e x y → y<x)
    (cycle : ∀ z∈C, 5 ≤ (univ.filter (a z)).card)
    (outside : ∀ x, demand 1 H x  ≤  (univ.filter (b x)).card+(univ.filter (e x)).card)
    (mix : ∀ x, let i := (univ.filter (fun z => a z x)).card; let o := (univ.filter (b x)).card
      i=0 ∨ o=0 ∨ i+o  ≤  3)
    (cross : ∀ x y, e x y → let i := (univ.filter (fun z => a z x)).card; let o := (univ.filter (b y)).card
      i=0 ∨ o=0 ∨ i+o  ≤  4) : C.card=0 := by
  classical
  let i (x : Fin 6) := (univ.filter (fun z => a z x)).card
  let o (x : Fin 6) := (univ.filter (b x)).card
  let d (x : Fin 6) := (univ.filter (e x)).card
  have ic (x) : i x  ≤  6 := by simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun z => a z x))
  have order (x : Fin 6) : d x  ≤  x.val := by
    have sub : univ.filter (e x) ⊆ Iio x := fun y hy => mem_Iio.mpr (earlier _ _ (mem_filter.mp hy).2)
    simpa [d] using card_le_card sub
  have cap (x : Fin 6) : d x  ≤  (univ.filter (fun t => t<x ∧ (i x=0 ∨ o t=0 ∨ i x+o t  ≤  4))).card := by
    apply card_le_card
    intro y hy
    have h := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,earlier _ _ h,cross x y h⟩
  have per (x) : (C.filter (fun z => a z x)).card ≤ min C.card (maximumIn 6 1 H x) := by
    apply le_min (card_le_card (filter_subset _ _))
    apply le_trans _ (max_bound 6 1 H i o d ic mix outside order cap x)
    exact card_le_card (filter_subset_filter _ (subset_univ C))
  have sum := sum_le_sum (s:=(univ:Finset (Fin 6))) (fun x _ => per x)
  have swap : (∑ x, (C.filter (fun z => a z x)).card)=∑ z∈C, (univ.filter (a z)).card := by simp only [card_filter]; rw [sum_comm]
  rw [swap] at sum
  by_contra! h
  have bound := high_table H (by omega)
  have id : 6-H.card=C.card := by omega
  rw [id] at bound
  have lower := sum_le_sum cycle
  simp only [sum_const,smul_eq_mul] at lower
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def ringSet (S : Finset V) := ∃ c : Fin 6 → V, Function.Injective c ∧ univ.image c=S ∧
    ∀ i, G.Adj (c i) (c (finRotate 6 i))

theorem six_complement_cycle [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5)
    (n : Fintype.card V=12) (low : ∀ x, 1 ≤ outdegree G x)
    (U : Finset V) (size : U.card=6) (heavy : ∀ x∈U, 6 ≤ outdegree G x) : ringSet G Uᶜ := by
  classical
  have cy : ∃ t ≤ 6, HasDirectedCycleOfLength G t := by
    by_contra! bad
    have seven : Free G 6 := fun ⟨t,ht,ct⟩ => bad t ht ct
    exact no_seven_motif G hl seven (δ:=1) (Or.inl ⟨n,rfl⟩) low U size heavy
  obtain ⟨t,le,ct⟩ := cy
  have eq : t=6 := by by_contra! h; exact hn ⟨t,by omega,ct⟩
  subst t
  obtain ⟨hg,c,ci,ce⟩ := ct
  have minl (s : ℕ) (ct : HasDirectedCycleOfLength G s) : 6 ≤ s := by by_contra! h; exact hn ⟨s,by omega,ct⟩
  have ch := short_chord G hl hg c ce minl
  let X := (univ.image c)ᶜ
  have sz : X.card=6 := by simp [X,card_compl,n,card_image_of_injective _ ci]
  rcases sinks_or_cycle G hl hn X sz with sinks|⟨f,fi,part,fe⟩
  · obtain ⟨f,fi,part,order⟩ := ordered_labels G.Adj X hl 6 sz sinks
    have edge (i : Fin 6) : G.Adj (c i) (c (jump i 1)) := by
      have eq : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [eq]; exact ce i
    let C := univ.filter (fun j => c j∈U)
    let H := univ.filter (fun j => f j∈U)
    have num := label_partition c f ci fi part (fun x => x∈U)
    have six : C.card+H.card=6 := by simpa [C,H,←num] using size
    have small : C.card=0 := by
      apply ordered_empty C H six (fun z x => G.Adj (c z) (f x)) (fun x z => G.Adj (f x) (c z))
        (fun x y => G.Adj (f x) (f y)) order
      · intro z hz
        have d := heavy _ (mem_filter.mp hz).2
        have p := label_partition c f ci fi part (G.Adj (c z))
        change outdegree G (c z)=_ at p
        have q := ch z
        omega
      · intro x
        rw [←label_partition c f ci fi part (G.Adj (f x))]
        by_cases h : f x∈U
        · simpa [demand,H,h,outdegree] using heavy _ h
        · simpa [demand,H,h,outdegree] using low (f x)
      · exact fun x => attachment G c edge expand_short.1 hl hn (f x)
      · exact fun x y arc => attachment_arc G c edge expand_short.1 hl hn arc
    refine ⟨c,ci,eq_of_subset_of_card_le ?_ ?_,ce⟩
    · intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      apply mem_compl.mpr
      intro inU
      have pos := card_pos.mpr (show C.Nonempty from ⟨j,mem_filter.mpr ⟨mem_univ _,inU⟩⟩)
      omega
    · simp [card_compl,n,size,card_image_of_injective _ ci]
  · rcases double_heavy G hl hn c f ci fi part ce fe U size heavy with eq|eq
    · exact ⟨f,fi,by simpa [X,eq] using part,fe⟩
    · exact ⟨c,ci,by rw [←eq,part]; simp [X],ce⟩
end CHUniform

namespace CHThirty
open Finset CHShen CHProfile CHOrder24 CHUniform OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

structure Root (v : V) (A B E : Finset V) : Prop where
  first : A=layer G v 1
  second : B=layer G v 2
  third : E=layer G v 3
  asize : A.card=6
  pair : (ball G v 2).card=7+B.card
  triple : (ball G v 3).card=(ball G v 2).card+E.card
  label : ∀ x, x∈A ↔ G.Adj v x
  ab : Disjoint A B
  ae : Disjoint A E
  be : Disjoint B E
  fromA : ∀ a∈A, ∀ y, G.Adj a y → y∈A ∨ y∈B
  fromB : ∀ b∈B, ∀ y, G.Adj b y → y∈A ∨ y∈B ∨ y∈E
  intoB : ∀ b∈B, ∃ a∈A, G.Adj a b
  intoE : ∀ e∈E, ∃ b∈B, G.Adj b e

theorem root (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6) (hn : Free G 5) (v : V) :
    Root G v (layer G v 1) (layer G v 2) (layer G v 3) := by
  classical
  let A := layer G v 1
  let B := layer G v 2
  let E := layer G v 3
  have l (x) : x∈A ↔ G.Adj v x := by simp [A,layer_one_eq_outNeighbors G hl]
  have ac : A.card=6 := by change (layer G v 1).card=6; rw [layer_one_eq_outNeighbors G hl]; exact reg v
  have a1 : A⊆ball G v 1 := fun _ h => mem_union_right _ h
  have b2 : B⊆ball G v 2 := fun _ h => mem_union_right _ h
  have ab := (disjoint_ball_layer G v 1).mono_left a1
  have ae := (disjoint_ball_layer G v 2).mono_left (a1.trans (ball_mono G v (by decide : 1 ≤ 2)))
  have be := (disjoint_ball_layer G v 2).mono_left b2
  have fA (a) (ha : a∈A) (y) (xy : G.Adj a y) : y∈A ∨ y∈B := by
    rcases mem_union.mp (adj_mem_ball_succ G v 1 (a1 ha) xy) with early|by'
    · rcases mem_union.mp early with self|ay
      · have eq := mem_singleton.mp self; subst y
        exact False.elim (not_adj_root_of_mem_ball G hl hn v (by decide : 1+1 ≤ 5) (a1 ha) xy)
      · exact Or.inl ay
    · exact Or.inr by'
  have nB (b) (hb : b∈B) : ∃ a∈A, G.Adj a b := by
    obtain ⟨late,a,ha,edge⟩ := (mem_nextLayer G _ _).mp hb
    rcases mem_union.mp ha with self|a'
    · have eq := mem_singleton.mp self; subst a
      exact False.elim (late (a1 ((l _).mpr edge)))
    · exact ⟨a,a',edge⟩
  refine ⟨rfl,rfl,rfl,ac,?_,card_ball_succ G v 2,l,ab,ae,be,fA,?_,nB,?_⟩
  · have eq := card_ball_succ G v 1
    rw [b1_card G hl reg] at eq
    exact eq
  · intro b hb y by'
    rcases mem_union.mp (adj_mem_ball_succ G v 2 (b2 hb) by') with near|far
    · rcases mem_union.mp near with close|by''
      · rcases mem_union.mp close with start|ay
        · have eq := mem_singleton.mp start; subst y
          exact False.elim (not_adj_root_of_mem_ball G hl hn v (by decide : 2+1 ≤ 5) (b2 hb) by')
        · exact Or.inl ay
      · exact Or.inr (Or.inl by'')
    · exact Or.inr (Or.inr far)
  · intro e he
    obtain ⟨late,b,hb,edge⟩ := (mem_nextLayer G _ _).mp he
    rcases mem_union.mp hb with close|bb
    · exact False.elim (late (adj_mem_ball_succ G v 1 close edge))
    · exact ⟨b,bb,edge⟩

theorem no_chords (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5) {S : Finset V} (cy : ringSet G S) :
    ∀ a∈S, (S.filter (G.Adj a)).card ≤ 1 := by
  obtain ⟨c,ci,eq,ce⟩ := cy
  intro a ha
  rw [←eq] at ha ⊢
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  rw [label_filter c ci]
  apply short_chord G hl (by decide : 2 ≤ 6) c ce
  intro t ct; by_contra! sm; exact hn ⟨t,by omega,ct⟩

theorem ring_if_positive (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5) {S : Finset V}
    (sz : S.card=6) (h : ∀ x∈S, ∃ y∈S, G.Adj x y) : ringSet G S := by
  rcases sinks_or_cycle G hl hn S sz with sink|cy
  · obtain ⟨x,hx,none⟩ := sink S Subset.rfl (card_pos.mp (by omega))
    obtain ⟨y,hy,xy⟩ := h x hx
    exact False.elim (none y hy xy)
  · exact cy

theorem positive_if_small {A B : Finset V} (reg : ∀ x, outdegree G x=6)
    (bs : B.card ≤ 5) (cover : ∀ a∈A, ∀ y, G.Adj a y → y∈A ∨ y∈B) :
    ∀ a∈A, ∃ y∈A, G.Adj a y := by
  classical
  intro a ha
  by_contra! bad
  have sub : N G a⊆B := fun y hy => (cover a ha y (mem_filter.mp hy).2).resolve_left (fun h => bad _ h (mem_filter.mp hy).2)
  have cap := card_le_card sub
  have sz : (N G a).card=6 := reg a
  omega

theorem cycle_prefix {A : Finset V} (cy : ringSet G A) (a : V) (ha : a∈A) (n : ℕ) (small : n ≤ 5) :
    ∃ P⊆A, P⊆ball G a n ∧ P.card=n+1 := by
  classical
  obtain ⟨c,ci,eq,ce⟩ := cy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (eq.symm ▸ ha : a∈univ.image c)
  have edge (i : Fin 6) : G.Adj (c i) (c (jump i 1)) := by
    have h : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
    rw [h]; exact ce i
  let f (t : Fin (n+1)) := c (jump i t.val)
  have inj : Function.Injective f := by
    intro t u h
    have e := ci h
    have inj6 : ∀ i : Fin 6, Function.Injective (fun j : Fin 6 => jump i j.val) := by decide +kernel
    let t' : Fin 6 := ⟨t.val,by have := t.isLt; omega⟩
    let u' : Fin 6 := ⟨u.val,by have := u.isLt; omega⟩
    exact Fin.ext (congrArg (fun z : Fin 6 => z.val) (inj6 i (show jump i t'.val=jump i u'.val from e)))
  refine ⟨univ.image f,?_,?_,by simp [card_image_of_injective _ inj]⟩
  · intro y hy; obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    rw [←eq]; exact mem_image_of_mem c (mem_univ _)
  · intro y hy; obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact ball_mono G _ (by have := t.isLt; omega : t.val ≤ n) (along G c edge i t.val)

theorem skinny {v : V} {A B E : Finset V} (root : Root G v A B E)
    (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6) (hn : Free G 5) (bs : B.card=5) :
    (∀ a∈A, E.card+8 ≤ (ball G a 2).card) ∧
    (E.card=6 → ∀ a∈A, 19 ≤ (ball G a 3).card) := by
  classical
  have cy := ring_if_positive G hl hn root.asize (positive_if_small G reg bs.le root.fromA)
  have one := no_chords G hl hn cy
  have complete (a) (ha : a∈A) : ∀ b∈B, G.Adj a b :=
    row_outside G A ha B (root.fromA a ha) (one a ha) (reg a).ge bs
  have bcut (b) (hb : b∈B) (y) (edge : G.Adj b y) : y∈B ∨ y∈E :=
    (root.fromB b hb y edge).resolve_left (fun ay => not_adj_root_of_mem_ball G hl hn y (by decide : 1+1 ≤ 5)
      (adj_mem_ball_succ G y 0 (self_mem_ball G y 0) (complete y ay b hb)) edge)
  have inside (a) (ha : a∈A) : B∪E ⊆ ball G a 2 := by
    intro y hy
    rcases mem_union.mp hy with by'|ey
    · exact ball_mono G _ (by decide : 1 ≤ 2) (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) (complete a ha y by'))
    · obtain ⟨b,hb,be⟩ := root.intoE y ey
      exact adj_mem_ball_succ G a 1 (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) (complete a ha b hb)) be
  have abE := disjoint_union_right.mpr ⟨root.ab,root.ae⟩
  constructor
  · intro a ha
    obtain ⟨P,pa,pb,pc⟩ := cycle_prefix G cy a ha 2 (by decide)
    have bound := card_le_card (union_subset pb (inside a ha))
    rw [card_union_of_disjoint (abE.mono_left pa),card_union_of_disjoint root.be,pc,bs] at bound
    omega
  · intro es a ha
    let S := B∪E
    let J := extN G S
    have sc : S.card=11 := by simp [S,card_union_of_disjoint root.be,es,bs]
    have jsize : 4 ≤ J.card := by
      by_contra! small
      let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
      letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
      letI : Nonempty S := (card_pos.mp (by omega : 0<S.card)).to_subtype
      have pos (x : S) : 3 ≤ outdegree D x := by
        have d := outdegree_le_induced_add_outside G S J x (fun _ e => rows_split G S x.property e)
        change outdegree G x.val ≤ outdegree D x+J.card at d
        rw [reg] at d; omega
      have free : Free D 5 := free_hom Subtype.val (fun _ _ e => e) hl hn
      exact free (shen_cycle D 3 5 (by decide) (by decide) (by simp [sc]) (fun x => hl x.val) pos)
    have asj : Disjoint A J := by
      refine disjoint_left.mpr ?_
      intro z hz hj
      obtain ⟨no,e,he,ez⟩ := (mem_extN G).mp hj
      rcases mem_union.mp he with eb|ee
      · exact no ((bcut e eb z ez).elim (mem_union_left _) (mem_union_right _))
      · obtain ⟨b,hb,be⟩ := root.intoE e ee
        exact not_adj_root_of_mem_ball G hl hn z (by decide : 2+1 ≤ 5)
          (adj_mem_ball_succ G z 1 (adj_mem_ball_succ G z 0 (self_mem_ball G z 0) (complete z hz b hb)) be) ez
    have sj : Disjoint S J := disjoint_left.mpr (fun _ h hj => ((mem_extN G).mp hj).1 h)
    have jball : J⊆ball G a 3 := by
      intro y hy
      obtain ⟨_,x,hx,e⟩ := (mem_extN G).mp hy
      exact adj_mem_ball_succ G a 2 (inside a ha hx) e
    obtain ⟨P,pa,pb,pc⟩ := cycle_prefix G cy a ha 3 (by decide)
    have bound := card_le_card (union_subset pb (union_subset ((inside a ha).trans (ball_mono G a (by decide : 2 ≤ 3))) jball))
    change (P∪(S∪J)).card ≤ (ball G a 3).card at bound
    rw [card_union_of_disjoint ((disjoint_union_right.mpr ⟨abE,asj⟩).mono_left pa),card_union_of_disjoint sj,pc,sc] at bound
    omega

theorem five_row (hl : ∀ x, ¬G.Adj x x) (hn : Free G 5) (low : ∀ x, 6 ≤ outdegree G x)
    (base : ∀ x, 12 ≤ (ball G x 2).card) (v : V) :
    30+(if 13 ≤ (ball G v 2).card then 1 else 0) ≤ (ball G v 2).card+(ball G v 3).card := by
  classical
  have b := base v
  change 12  ≤  (ball G v 2).card at b
  have next : (ball G v 3).card=(ball G v 2).card+(layer G v 3).card := card_ball_succ G v 2
  by_contra! smallRow
  have short : (layer G v 3).card<6 := by split at smallRow <;> omega
  obtain ⟨W,wt,ne,Q,qd,ql,qn,sz,deg,U,us,uh⟩ := projected_six G 5 hl low hn v (by decide) short
  letI := wt
  letI := ne
  letI := qd
  by_cases b12 : (ball G v 2).card=12
  · apply no_eleven_motif Q ql qn (by omega) _ U us uh
    intro x; have := deg x; omega
  by_cases b13 : (ball G v 2).card=13
  · apply no_twelve_motif Q ql qn (by omega) _ U us uh
    intro x; have := deg x; rw [if_pos (by omega)] at smallRow; omega
  · apply qn
    rw [if_pos (by omega)] at smallRow
    apply shen_cycle Q 3 5 (by decide) (by decide) (by omega) ql
    intro x; have := deg x; omega

theorem uniform [Nonempty V] (sz : Fintype.card V=30) (hl : ∀ x, ¬G.Adj x x)
    (reg : ∀ x, outdegree G x=6) (hn : Free G 5) :
    ∀ v, (ball G v 2).card=13 ∧ (ball G v 3).card=18 := by
  classical
  let q (v : V) := (ball G v 2).card
  let t (v : V) := (ball G v 3).card
  let s (v : V) := q v+t v-30
  let X := univ.filter (fun v => s v=0)
  let H := univ.filter (fun v => 14 ≤ q v ∧ 19 ≤ t v)
  have f3 : Free G 3 := fun ⟨t,le,cy⟩ => hn ⟨t,by omega,cy⟩
  have base : ∀ x,12 ≤ q x := (six_balls G 6 (by decide) (by decide) hl reg f3).1
  have row : ∀ x,30+(if 13 ≤ q x then 1 else 0) ≤ q x+t x := five_row G hl hn (fun x => (reg x).ge) base
  have de (x) : q x+t x=30+s x := by have h := row x; dsimp [s]; omega
  have total : (∑ x,s x) ≤ 30 := by
    have ag := sum_two_radii G (by decide : 2+3 ≤ 5) hl hn
    change (∑ v, (q v+t v))  ≤  _ at ag
    simp only [de,sum_add_distrib,sum_const,smul_eq_mul,card_univ,sz] at ag
    omega
  have charge (v : V) : (if v∈Xᶜ then 1 else 0)+(if v∈H then 2 else 0) ≤ s v := by
    have d := de v
    by_cases x : s v=0 <;> by_cases h : 14 ≤ q v ∧ 19 ≤ t v <;> simp [X,H,x,h] <;> omega
  have mass := sum_le_sum (s:=(univ:Finset V)) (fun v _ => charge v)
  simp only [sum_add_distrib,sum_ite,filter_mem_eq_inter,univ_inter,sum_const_zero,add_zero,sum_const,smul_eq_mul,mul_one,card_compl,sz] at mass
  have xsz : X.card ≤ 30 := by simpa [sz] using card_le_univ X
  have demand (x) (hx : x∈X) : 6 ≤ (H.filter (G.Adj x)).card := by
    have zero : s x=0 := (mem_filter.mp hx).2
    have d := de x
    have b := base x
    have limited := row x
    have qx : q x=12 := by split at limited <;> omega
    have tx : t x=18 := by omega
    let A := layer G x 1
    let B := layer G x 2
    let E := layer G x 3
    have r := root G hl reg hn x
    have eq1 : q x=7+B.card := r.pair
    have eq2 : t x=q x+E.card := r.triple
    have bs : B.card=5 := by omega
    have es : E.card=6 := by omega
    obtain ⟨g2,g3⟩ := skinny G r hl reg hn bs
    have sub : A ⊆ H.filter (G.Adj x) := by
      intro a ha
      have q0 : E.card+8 ≤ q a := g2 a ha
      have t0 : 19 ≤ t a := g3 es a ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(r.label _).mp ha⟩
    exact r.asize ▸ card_le_card sub
  have receive (y) (hy : y∈H) : (X.filter (fun x => G.Adj x y)).card ≤ 11 := by
    have b : 14 ≤ q y ∧ 19 ≤ t y := (mem_filter.mp hy).2
    have dis : Disjoint (ball G y 3) (X.filter (fun x => G.Adj x y)) :=
      disjoint_left.mpr (fun _ a c => not_adj_root_of_mem_ball G hl hn y (by decide : 3+1 ≤ 5) a (mem_filter.mp c).2)
    have cap := card_le_univ (ball G y 3 ∪ X.filter (fun x => G.Adj x y))
    rw [card_union_of_disjoint dis,sz] at cap
    change t y + _  ≤  _ at cap
    omega
  have swap : (∑ x∈X, (H.filter (G.Adj x)).card)=∑ y∈H,(X.filter (fun x => G.Adj x y)).card := by simp only [card_filter]; rw [sum_comm]
  have outgoing := sum_le_sum demand
  have incoming := sum_le_sum receive
  rw [swap] at outgoing
  simp only [sum_const,smul_eq_mul] at outgoing incoming
  have empty : X.card=0 := by omega
  have positive (v : V) : 1 ≤ s v := by
    by_contra! h
    have hz : v∈X := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have big := card_pos.mpr ⟨v,hz⟩
    omega
  have every (v : V) : s v=1 := by
    by_contra! bad
    have p := positive v
    have big := sum_lt_sum (s:=(univ:Finset V)) (fun x _ => positive x) ⟨v,mem_univ _,by omega⟩
    simp only [sum_const,card_univ,smul_eq_mul,mul_one,sz] at big
    omega
  have maxQ (v : V) : q v ≤ 13 := by
    by_contra! large
    have d := de v
    rw [every] at d
    have next : t v=q v+(layer G v 3).card := card_ball_succ G v 2
    obtain ⟨W,wt,ne,Q,qd,ql,qn,order,deg,_,_,_⟩ := projected_six G 5 hl (fun x => (reg x).ge) hn v (by decide) (by omega)
    letI := wt
    letI := ne
    letI := qd
    change Fintype.card W+1=q v at order
    apply qn
    apply shen_cycle Q 3 5 (by decide) (by decide) (by omega) ql
    intro x; have := deg x; omega
  intro v
  have lo := base v
  have hi := maxQ v
  have d := de v
  rw [every] at d
  by_cases b : q v=12
  · have r := root G hl reg hn v
    have eq1 : q v=7+(layer G v 2).card := r.pair
    have eq2 : t v=q v+(layer G v 3).card := r.triple
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(layer G v 1).card by rw [r.asize]; decide)
    have l := (skinny G r hl reg hn (by omega)).1 a ha
    change _ ≤ q a at l
    have u := maxQ a
    omega
  · change q v=13 ∧ t v=18
    omega

theorem ring_second [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6)
    (hn : Free G 5) {v : V} {A B E : Finset V} (r : Root G v A B E)
    (bs : B.card=6) (es : E.card=5) : ringSet G B := by
  classical
  let S := A∪B
  let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  have n : Fintype.card S=12 := by rw [Fintype.card_coe]; simp only [S,card_union_of_disjoint r.ab,r.asize,bs]
  letI : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let U := univ.filter (fun x : S => x.val∈A)
  have eq : U.image Subtype.val=A := by
    ext y
    constructor
    · intro hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact (mem_filter.mp hx).2
    · intro hy
      let x : S := ⟨y,mem_union_left _ hy⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  have us : U.card=6 := by rw [←r.asize,←eq,card_image_of_injective _ Subtype.val_injective]
  have full (x : S) (hx : x∈U) : 6 ≤ outdegree D x := by
    have closed (y) (xy : G.Adj x.val y) : y∈S := (r.fromA x.val (mem_filter.mp hx).2 y xy).elim (mem_union_left _) (mem_union_right _)
    have d := outdegree_induced_eq_of_subset G S x closed
    change outdegree D x=_ at d; rw [d,reg]
  have low (x : S) : 1 ≤ outdegree D x := by
    have cover (y) (e : G.Adj x.val y) : y∈S ∨ y∈E := by
      rcases mem_union.mp x.property with ax|bx
      · exact Or.inl ((r.fromA x.val ax y e).elim (mem_union_left _) (mem_union_right _))
      · rcases r.fromB x.val bx y e with a|b|e
        · exact Or.inl (mem_union_left _ a)
        · exact Or.inl (mem_union_right _ b)
        · exact Or.inr e
    have d := outdegree_le_induced_add_outside G S E x cover
    change outdegree G x.val ≤ outdegree D x+E.card at d
    rw [reg] at d; omega
  obtain ⟨f,fi,part,fe⟩ := six_complement_cycle D (fun x => hl x.val) (free_hom Subtype.val (fun _ _ e => e) hl hn) n low U us full
  let c (i : Fin 6) := (f i).val
  have ci : Function.Injective c := Subtype.val_injective.comp fi
  refine ⟨c,ci,eq_of_subset_of_card_le ?_ (by simp [bs,card_image_of_injective _ ci]),fe⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  have ins := (f i).property
  have ext : f i∈Uᶜ := part ▸ mem_image_of_mem f (mem_univ i)
  exact (mem_union.mp ins).resolve_left (fun h => (mem_compl.mp ext) (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem ring_root [Nonempty V] (hl : ∀ x, ¬G.Adj x x) (reg : ∀ x, outdegree G x=6)
    (hn : Free G 5) (all : ∀ v, (ball G v 2).card=13 ∧ (ball G v 3).card=18) :
    ∃ v, ringSet G (layer G v 1) ∧ ringSet G (layer G v 2) := by
  classical
  have second (v : V) : ringSet G (layer G v 2) := by
    have r := root G hl reg hn v
    have p := r.pair
    have t := r.triple
    have d := all v
    exact ring_second G hl reg hn r (by omega) (by omega)
  let v : V := Classical.choice inferInstance
  let A := layer G v 1
  let B := layer G v 2
  have r := root G hl reg hn v
  rcases sinks_or_cycle G hl hn A r.asize with sink|cy
  · obtain ⟨a,ha,none⟩ := sink A Subset.rfl (card_pos.mp (by have := r.asize; change 0<(layer G v 1).card; omega))
    have sub : N G a⊆B := fun y hy => (r.fromA a ha y (mem_filter.mp hy).2).resolve_left (fun ay => none y ay (mem_filter.mp hy).2)
    have eq : N G a=B := eq_of_subset_of_card_le sub (by have p := r.pair; have d := all v; change (layer G v 2).card ≤ outdegree G a; rw [reg]; omega)
    have label : layer G a 1=B := (layer_one_eq_outNeighbors G hl a).trans eq
    exact ⟨a,label.symm ▸ second v,second a⟩
  · exact ⟨v,cy,second v⟩

theorem order30 [Nonempty V] (sz : Fintype.card V=30) (hl : ∀ x, ¬G.Adj x x)
    (reg : ∀ x, outdegree G x=6) (hn : Free G 5) : False := by
  classical
  have all := uniform G sz hl reg hn
  obtain ⟨v,ca,cb⟩ := ring_root G hl reg hn all
  let A := layer G v 1
  let B := layer G v 2
  let E := layer G v 3
  have r := root G hl reg hn v
  have aone := no_chords G hl hn ca
  have bone := no_chords G hl hn cb
  have bs : B.card=6 := by have p := r.pair; have d := all v; change (layer G v 2).card=6; omega
  have es : E.card=5 := by have p := r.triple; have d := all v; change (layer G v 3).card=5; omega
  have ban (b) (hb : b∈B) (a) (ha : a∈A) : ¬G.Adj b a := by
    obtain ⟨c,ci,enum,ce⟩ := cb
    have edge (i : Fin 6) : G.Adj (c i) (c (jump i 1)) := by
      have eq : jump i 1=finRotate 6 i := by apply Fin.ext; simp [jump,finRotate_apply,Fin.val_add]
      rw [eq]; exact ce i
    have cap := attachment G c edge expand_short.1 hl hn a
    obtain ⟨j,_,hj⟩ := mem_image.mp (enum.symm ▸ hb : b∈univ.image c)
    have bound : 5 ≤ (outgoing G c a).card := by
      have split : N G a⊆A.filter (G.Adj a)∪B.filter (G.Adj a) := by
        intro y hy
        have arc := (mem_filter.mp hy).2
        exact (r.fromA a ha y arc).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨h,arc⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨h,arc⟩))
      have num := card_le_card split
      have d := card_union_le (A.filter (G.Adj a)) (B.filter (G.Adj a))
      have cnt := label_filter c ci (G.Adj a)
      change (univ.image c)=B at enum
      rw [enum] at cnt
      have small := aone a ha
      have actual : (N G a).card=6 := reg a
      change 5 ≤ (univ.filter (fun i => G.Adj a (c i))).card
      change (A.filter (G.Adj a)).card ≤ 1 at small
      omega
    intro e
    have pos := card_pos.mpr (show (incoming G c a).Nonempty from ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ e⟩⟩)
    omega
  have cover (b) (hb : b∈B) (y) (by' : G.Adj b y) := (r.fromB b hb y by').resolve_left (fun ay => ban b hb y ay by')
  have complete (b) (hb : b∈B) := row_outside G B hb E (cover b hb) (bone b hb) (reg b).ge es
  obtain ⟨e,he,sink⟩ := small_sink G hl (g:=6) hn E (by omega) E Subset.rfl (card_pos.mp (by omega))
  obtain ⟨c,ci,enum,ce⟩ := cb
  let i : Fin 6 := 0
  let j := finRotate 6 i
  let k := finRotate 6 j
  let b := c i
  have mem (i : Fin 6) : c i∈B := by change c i∈layer G v 2; rw [←enum]; exact mem_image_of_mem c (mem_univ _)
  have bw := complete b (mem i) e he
  have first : G.Adj b (c j) := ce i
  have second : G.Adj (c j) (c k) := ce j
  have secondBall : c k∈ball G b 2 := adj_mem_ball_succ G b 1 (adj_mem_ball_succ G b 0 (self_mem_ball G b 0) first) second
  have no : ¬G.Adj b (c k) := by
    intro arc
    have m (t) (ct : HasDirectedCycleOfLength G t) : 6 ≤ t := by by_contra! h; exact hn ⟨t,by omega,ct⟩
    have chord := OMA.CHChord.shortest_cycle_only_successor G hl 6 (by decide) c ce m (i:=i) (j:=k) arc
    exact (by decide : k≠finRotate 6 i) chord
  have late : c k∉ball G b 1 := by
    intro h
    rcases mem_union.mp h with early|nbr
    · exact (by decide : k≠i) (ci (mem_singleton.mp early))
    · change c k∈layer G b 1 at nbr; rw [layer_one_eq_outNeighbors G hl] at nbr; exact no (mem_filter.mp nbr).2
  have avoids (y) (ey : G.Adj e y) : y∉B ∧ y∉E := by
    refine ⟨fun hb => ?_,fun ye => sink y ye ey⟩
    exact not_adj_root_of_mem_ball G hl hn y (by decide : 1+1 ≤ 5) (adj_mem_ball_succ G y 0 (self_mem_ball G y 0) (complete y hb e he)) ey
  have sub : N G e⊆ball G b 2 := fun y hy => adj_mem_ball_succ G b 1 (adj_mem_ball_succ G b 0 (self_mem_ball G b 0) bw) (mem_filter.mp hy).2
  have dis : Disjoint (N G e) (ball G b 1) := by
    refine disjoint_left.mpr ?_
    intro y hy near
    have ex := avoids y (mem_filter.mp hy).2
    rcases mem_union.mp near with self|nbr
    · exact ex.1 ((mem_singleton.mp self).symm ▸ mem i)
    · change y∈layer G b 1 at nbr
      rw [layer_one_eq_outNeighbors G hl] at nbr
      exact (cover b (mem i) y (mem_filter.mp nbr).2).elim ex.1 ex.2
  have large := more_second G hl reg b (N G e) sub dis (c k) secondBall late
    (fun h => (avoids _ (mem_filter.mp h).2).1 (mem k))
  have size : (N G e).card=6 := reg e
  have ordinary := all b
  omega

end CHThirty

namespace CHSix
open Finset CHShen CHProfile CHOrder24 CHThirty OMA.R_opg_caccetta_haggkvist_conjecture_R1 OMA.S_opg_caccetta_haggkvist_conjecture
theorem six_all {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, 6 ≤ outdegree G x) :
    ∃ t ≤ ⌈(Fintype.card V : ℚ)/6⌉₊, HasDirectedCycleOfLength G t := by
  classical
  let K := ⌈(Fintype.card V : ℚ)/6⌉₊
  have order : Fintype.card V ≤ K*6 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℚ)<6)).mp (Nat.le_ceil ((Fintype.card V:ℚ)/6))
  have cardgt := (hd (Classical.arbitrary V)).trans_lt (outdegree_lt_card G hl _)
  by_cases high : 7 ≤ K
  · by_contra hn
    have cond : 2*(6-1) ≤ K ∨ (3≤6 ∧ K=2*6-3) ∨ (4≤6 ∧ K=2*6-4) ∨ (6≤6 ∧ K=2*6-5) := by omega
    have major := OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.degree_deficit 6 K (by decide) cond V G hl (fun x => (by decide : 1≤6).trans (hd x)) hn
    have zero : (∑ x, (6-outdegree G x))=0 := sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hd x))
    rw [zero,add_zero] at major
    omega
  change ∃ t ≤ K, HasDirectedCycleOfLength G t
  rcases (by omega : K=2 ∨ K=3 ∨ K=4 ∨ K=5 ∨ K=6) with h|h|h|h|h
  · rw [h]; exact ⟨2,le_rfl,OMA.CHReciprocity.digon_of_double_degree G hl 6 hd (by omega)⟩
  · rw [h]; exact six_short G 6 3 (by decide) (by decide) (Or.inl ⟨rfl,by omega⟩) hl hd
  · rw [h]
    by_cases n : Fintype.card V=24
    · exact CHOrder24.order24 G n hl hd
    · exact six_short G 6 4 (by decide) (by decide) (Or.inr ⟨rfl,by omega⟩) hl hd
  · rw [h]
    by_cases n : Fintype.card V=30
    · by_contra hn
      obtain ⟨D,decD,embed,reg⟩ := OMA.CHCore.exists_thinning G (fun _ => 6) hd
      letI : DecidableRel D.Adj := decD
      exact order30 D n (fun x d => hl x (embed _ _ d)) reg (free_hom id embed hl hn)
    · exact order29 G hl hd (by omega)
  · rw [h]; exact six_36 G hl hd (by omega)
end CHSix

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H4 := by
  intro V _ _ G _ r hr _ hl deg _ _ _ _ _
  subst r
  exact CHSix.six_all G hl (fun x => (deg x).ge)
