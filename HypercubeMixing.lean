import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling the lazy hypercube walk

We represent laws by their expectations on real-valued tests. A transition
is an averaging operator, and its marginal identities are identities on
tests pulled back along the coordinate projections.
-/

open scoped BigOperators

namespace HypercubeMixing

noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool

def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

theorem average_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem average_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, hc]

theorem average_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  rw [average, ← Finset.mul_sum, mul_div_assoc, average]

theorem average_sum {α β : Type*} [Fintype α] [Fintype β] (f : β → α → ℝ) :
    average (fun x => ∑ i, f i x) = ∑ i, average (f i) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem average_abs {α : Type*} [Fintype α] (f : α → ℝ) :
    |average f| ≤ average (fun x => |f x|) := by
  have hc : 0 ≤ (Fintype.card α : ℝ) := by positivity
  simp only [average, abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

def refresh (i : Fin n) (b : Bool) (x : Cube n) : Cube n :=
  Function.update x i b

def singleStep (f : Cube (n + 1) → ℝ) (x : Cube (n + 1)) : ℝ :=
  average fun i : Fin (n + 1) => average fun b : Bool => f (refresh i b x)

def sharedStep (f : Cube (n + 1) × Cube (n + 1) → ℝ)
    (p : Cube (n + 1) × Cube (n + 1)) : ℝ :=
  average fun i : Fin (n + 1) =>
    average fun b : Bool => f (refresh i b p.1, refresh i b p.2)

def evolve {α : Type*} (step : (α → ℝ) → α → ℝ) : ℕ → (α → ℝ) → α → ℝ
  | 0, f => f
  | t + 1, f => step (evolve step t f)

theorem shared_fst (t : ℕ) (f : Cube (n + 1) → ℝ) (p : Cube (n + 1) × Cube (n + 1)) :
    evolve sharedStep t (fun q => f q.1) p = evolve singleStep t f p.1 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [evolve, sharedStep, singleStep, ih]

theorem shared_snd (t : ℕ) (f : Cube (n + 1) → ℝ) (p : Cube (n + 1) × Cube (n + 1)) :
    evolve sharedStep t (fun q => f q.2) p = evolve singleStep t f p.2 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [evolve, sharedStep, singleStep, ih]

theorem shared_sub (t : ℕ) (f g : Cube (n + 1) × Cube (n + 1) → ℝ) (p) :
    evolve sharedStep t (fun q => f q - g q) p =
      evolve sharedStep t f p - evolve sharedStep t g p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [evolve, sharedStep, ih, average, Finset.sum_sub_distrib, sub_div]

theorem shared_abs (t : ℕ) (f : Cube (n + 1) × Cube (n + 1) → ℝ) (p) :
    |evolve sharedStep t f p| ≤ evolve sharedStep t (fun q => |f q|) p := by
  induction t generalizing p with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [evolve, sharedStep]
    apply (average_abs _).trans
    apply average_mono
    intro i
    apply (average_abs _).trans
    exact average_mono fun b => ih _

theorem shared_mono (t : ℕ) {f g : Cube (n + 1) × Cube (n + 1) → ℝ}
    (h : ∀ p, f p ≤ g p) (p) : evolve sharedStep t f p ≤ evolve sharedStep t g p := by
  induction t generalizing p with
  | zero => exact h p
  | succ t ih => exact average_mono fun i => average_mono fun b => ih _

theorem shared_sum {β : Type*} [Fintype β] (t : ℕ)
    (f : β → Cube (n + 1) × Cube (n + 1) → ℝ) (p) :
    evolve sharedStep t (fun q => ∑ i, f i q) p = ∑ i, evolve sharedStep t (f i) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [evolve, sharedStep, ih, average_sum]

def disagreement (j : Fin (n + 1)) (p : Cube (n + 1) × Cube (n + 1)) : ℝ :=
  if p.1 j = p.2 j then 0 else 1

def retention (n : ℕ) : ℝ := (n : ℝ) / (n + 1 : ℝ)

theorem sharedStep_disagreement (j : Fin (n + 1)) (p : Cube (n + 1) × Cube (n + 1)) :
    sharedStep (disagreement j) p = retention n * disagreement j p := by
  classical
  unfold sharedStep
  have h (i : Fin (n + 1)) : (average fun b : Bool =>
      disagreement j (refresh i b p.1, refresh i b p.2)) =
        if i = j then 0 else disagreement j p := by
    by_cases hi : i = j
    · subst i
      simp [disagreement, refresh, average_const]
    · have hj : j ≠ i := Ne.symm hi
      simp [hi, hj, disagreement, refresh, Function.update_of_ne, average_const]
  simp_rw [h]
  unfold average retention
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [ite_true, add_zero, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl (g := fun _ => disagreement j p) (by
    intro i hi
    simp [(Finset.mem_erase.mp hi).1])]
  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  ring

theorem evolve_disagreement (t : ℕ) (j : Fin (n + 1)) (p : Cube (n + 1) × Cube (n + 1)) :
    evolve sharedStep t (disagreement j) p = retention n ^ t * disagreement j p := by
  induction t generalizing p with
  | zero => simp [evolve]
  | succ t ih =>
    simp only [evolve, sharedStep, ih, average_mul]
    change retention n ^ t * sharedStep (disagreement j) p = _
    rw [sharedStep_disagreement, pow_succ, mul_assoc]

def flip (i : Fin n) (x : Cube n) : Cube n :=
  refresh i (!x i) x

theorem flip_involutive (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, refresh]
  · simp [flip, refresh, Function.update_of_ne, h]

theorem bool_average_refresh (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    (average fun b : Bool => f (refresh i b x)) = (f x + f (flip i x)) / 2 := by
  have hx : refresh i (x i) x = x := by simp [refresh]
  cases h : x i <;> simp [average, flip, h] at hx ⊢
  · rw [hx, add_comm]
  · rw [hx]

theorem uniform_refresh (i : Fin n) (f : Cube n → ℝ) :
    (average fun x => average fun b : Bool => f (refresh i b x)) = average f := by
  let e : Cube n ≃ Cube n := (flip_involutive i).toPerm (flip i)
  have he : (∑ x, f (flip i x)) = ∑ x, f x := e.sum_comp f
  simp_rw [bool_average_refresh]
  simp only [average, ← Finset.sum_div, Finset.sum_add_distrib, he]
  ring

theorem average_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (average fun x => average fun y => f x y) =
      (average fun y => average fun x => f x y) := by
  simp only [average, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ)]

theorem uniform_stationary (f : Cube (n + 1) → ℝ) :
    (average fun x => singleStep f x) = average f := by
  unfold singleStep
  rw [average_comm]
  simp_rw [uniform_refresh]
  exact average_const _

theorem uniform_stationary_iterate (t : ℕ) (f : Cube (n + 1) → ℝ) :
    (average fun x => evolve singleStep t f x) = average f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (average fun x => singleStep (evolve singleStep t f) x) = average f
    rw [uniform_stationary, ih]

def eventTest {α : Type*} [DecidableEq α] (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then 1 else 0

def offDiagonal {α : Type*} [DecidableEq α] (p : α × α) : ℝ :=
  if p.1 = p.2 then 0 else 1

/-- A finite law takes an event test to its probability. -/
def totalVariation {α : Type*} [DecidableEq α] (μ ν : (α → ℝ) → ℝ) : ℝ :=
  sSup (Set.range fun A : Finset α => |μ (eventTest A) - ν (eventTest A)|)

/-- The coupling inequality in the expectation representation. -/
theorem totalVariation_le_coupling {α : Type*} [DecidableEq α]
    (μ ν : (α → ℝ) → ℝ) (joint : (α × α → ℝ) → ℝ)
    (fst : ∀ f, joint (fun p => f p.1) = μ f)
    (snd : ∀ f, joint (fun p => f p.2) = ν f)
    (sub : ∀ f g, joint (fun p => f p - g p) = joint f - joint g)
    (abs_le : ∀ f, |joint f| ≤ joint (fun p => |f p|))
    (mono : ∀ {f g}, (∀ p, f p ≤ g p) → joint f ≤ joint g) :
    totalVariation μ ν ≤ joint offDiagonal := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨A, rfl⟩
  dsimp only
  rw [← fst, ← snd, ← sub]
  refine (abs_le _).trans (mono ?_)
  intro p
  by_cases h : p.1 = p.2
  · simp [offDiagonal, h]
  · by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.2 ∈ A <;>
      norm_num [eventTest, offDiagonal, h, h₁, h₂]

theorem offDiagonal_le_sum (p : Cube (n + 1) × Cube (n + 1)) :
    offDiagonal p ≤ ∑ j, disagreement j p := by
  classical
  have hnonneg (j : Fin (n + 1)) : 0 ≤ disagreement j p := by
    unfold disagreement
    split <;> norm_num
  by_cases h : p.1 = p.2
  · simpa [offDiagonal, h] using Finset.sum_nonneg (fun j _ => hnonneg j)
  · have hj : ∃ j, p.1 j ≠ p.2 j := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨j, hj⟩ := hj
    have hj' := Finset.single_le_sum (f := fun j => disagreement j p)
      (fun j _ => hnonneg j) (Finset.mem_univ j)
    rw [show disagreement j p = 1 by simp [disagreement, hj]] at hj'
    simpa [offDiagonal, h] using hj'

theorem shared_offDiagonal_bound (t : ℕ) (p : Cube (n + 1) × Cube (n + 1)) :
    evolve sharedStep t offDiagonal p ≤ (n + 1 : ℝ) * retention n ^ t := by
  refine (shared_mono t offDiagonal_le_sum p).trans ?_
  rw [shared_sum]
  simp_rw [evolve_disagreement]
  calc
    (∑ j : Fin (n + 1), retention n ^ t * disagreement j p) ≤
        ∑ _j : Fin (n + 1), retention n ^ t := by
      apply Finset.sum_le_sum
      intro j _
      have hj : disagreement j p ≤ 1 := by unfold disagreement; split <;> norm_num
      have hr : 0 ≤ retention n ^ t := by unfold retention; positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj hr
    _ = _ := by simp [nsmul_eq_mul]

/-- Start the first walk at x and the second walk at a uniform vertex. -/
def jointLaw (x : Cube (n + 1)) (t : ℕ)
    (f : Cube (n + 1) × Cube (n + 1) → ℝ) : ℝ :=
  average fun y => evolve sharedStep t f (x, y)

/-- Levin–Peres's shared-coordinate coupling yields the finite-time mixing bound. -/
theorem hypercube_mixing_bound (x : Cube (n + 1)) (t : ℕ) :
    totalVariation (fun f => evolve singleStep t f x) average ≤
      (n + 1 : ℝ) * (1 - 1 / (n + 1 : ℝ)) ^ t := by
  have hr : retention n = 1 - 1 / (n + 1 : ℝ) := by
    unfold retention
    have h : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [← hr]
  refine (totalVariation_le_coupling _ _ (jointLaw x t) ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro f
    simp [jointLaw, shared_fst, average_const]
  · intro f
    simpa only [jointLaw, shared_snd] using uniform_stationary_iterate t f
  · intro f g
    simp [jointLaw, shared_sub, average, Finset.sum_sub_distrib, sub_div]
  · intro f
    exact (average_abs _).trans (average_mono fun y => shared_abs t f (x, y))
  · intro f g h
    exact average_mono fun y => shared_mono t h (x, y)
  · calc
      jointLaw x t offDiagonal ≤ average (fun _ : Cube (n + 1) =>
          (n + 1 : ℝ) * retention n ^ t) :=
        average_mono fun y => shared_offDiagonal_bound t (x, y)
      _ = _ := average_const _

#print axioms hypercube_mixing_bound

end

end HypercubeMixing
