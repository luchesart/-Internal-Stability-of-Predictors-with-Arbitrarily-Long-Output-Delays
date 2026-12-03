import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Ring.Regular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Order
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

/-! Source module Article15.PowerDecay -/
section CombinedSource0

/-! Quantitative extension of the Gelfand argument in C2/NGammaRealizationDecay.lean.
The finite prefix is bounded explicitly, giving all-time exponential decay. -/
noncomputable section
open scoped Topology
namespace Article15

/-- Spectral-radius stability gives a quantitative exponential bound for all
powers. This includes the finite transient, not only eventual convergence. -/
theorem exponential_powers_of_spectralRadius_lt_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (a : R) (ha : spectralRadius ℂ a < 1) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * q ^ n := by
  obtain ⟨q, hq, hq1⟩ := exists_between ha
  have hq0 : 0 < q := lt_of_le_of_lt bot_le hq
  have hqtop : q ≠ ⊤ := ne_of_lt (hq1.trans_le le_top)
  have hc0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt hq0) hqtop
  have hc1 : q.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hqtop (by simp)).2 hq1
  have he := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds hq)
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, ‖a ^ n‖ ≤ q.toReal ^ n := by
    filter_upwards [he, Filter.eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hroot : ‖a ^ n‖ ^ (1 / (n : ℝ)) < q.toReal := by
      rw [← ENNReal.ofReal_toReal hqtop] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff hc0).mp hn
    have hp := (Real.rpow_inv_lt_iff_of_pos (norm_nonneg (a ^ n)) hc0.le hnR).mp
      (by simpa only [one_div] using hroot)
    simpa only [Real.rpow_natCast] using hp.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  let K : ℝ := max 1 (∑ n ∈ Finset.range N, ‖a ^ n‖ / q.toReal ^ n)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, q.toReal, lt_of_lt_of_le zero_lt_one hK, hc0, hc1, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_mul_of_one_le_left (by positivity) hK)
  · have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : ‖a ^ n‖ / q.toReal ^ n ≤ K := by
      apply le_trans (Finset.single_le_sum (fun i _ => by positivity) hnN)
      exact le_max_right _ _
    exact (div_le_iff₀ (pow_pos hc0 n)).mp hle


end Article15
end
end CombinedSource0

/-! Source module Article15.PhaseCharacteristic -/
section CombinedSource1

/-! Determinant and characteristic-polynomial components of Propositions 5.1
and 5.5. The nilpotent extension theorem is for an explicitly constructed
block-triangular realization, under arbitrary coordinate permutations. It is
complemented by the concrete fast-delay permutation proof in DelayResidues.lean.
The Schur-complement results retain every state and all cross-block couplings. -/
noncomputable section
namespace Article15
open Matrix Polynomial
open scoped BigOperators

section RedundantStates
variable {n k f : Type*} [Fintype n] [Fintype k] [Fintype f]
variable [DecidableEq n] [DecidableEq k] [DecidableEq f]

/-- A retained subsystem and a driven, non-feedback redundant state block. -/
def redundantExtension (A : Matrix n n ℂ) (C : Matrix k n ℂ)
    (N : Matrix k k ℂ) : Matrix (n ⊕ k) (n ⊕ k) ℂ :=
  Matrix.fromBlocks A 0 C N

/-- All nilpotent redundant states contribute precisely zero roots. -/
theorem redundantExtension_charpoly (A : Matrix n n ℂ) (C : Matrix k n ℂ)
    (N : Matrix k k ℂ) (hN : IsNilpotent N) :
    (redundantExtension A C N).charpoly = X ^ Fintype.card k * A.charpoly := by
  have hchar : N.charpoly = X ^ Fintype.card k := by
    exact sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  simp [redundantExtension, hchar, mul_comm]

/-- Coordinate permutations cannot change the characteristic identity. -/
theorem reindexed_redundantExtension_charpoly (e : (n ⊕ k) ≃ f)
    (A : Matrix n n ℂ) (C : Matrix k n ℂ) (N : Matrix k k ℂ)
    (hN : IsNilpotent N) :
    (Matrix.reindex e e (redundantExtension A C N)).charpoly =
      X ^ Fintype.card k * A.charpoly := by
  rw [Matrix.charpoly_reindex, redundantExtension_charpoly A C N hN]

/-- Exact equivalence of nonzero characteristic roots, with no mode cancellation. -/
theorem redundantExtension_nonzero_roots (A : Matrix n n ℂ) (C : Matrix k n ℂ)
    (N : Matrix k k ℂ) (hN : IsNilpotent N) (z : ℂ) (hz : z ≠ 0) :
    (redundantExtension A C N).charpoly.eval z = 0 ↔ A.charpoly.eval z = 0 := by
  rw [redundantExtension_charpoly A C N hN]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, hz]

/-- Schur stability is preserved in both directions by the nilpotent extension,
including arbitrary initial values in its redundant coordinates. -/
theorem redundantExtension_schur_iff (A : Matrix n n ℂ) (C : Matrix k n ℂ)
    (N : Matrix k k ℂ) (hN : IsNilpotent N) :
    (∀ z : ℂ, (redundantExtension A C N).charpoly.eval z = 0 → ‖z‖ < 1) ↔
      (∀ z : ℂ, A.charpoly.eval z = 0 → ‖z‖ < 1) := by
  rw [redundantExtension_charpoly A C N hN]
  constructor
  · intro h z hz
    apply h z
    simp [hz]
  · intro h z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_eq_zero] at hz
    rcases hz with hz | hz
    · have hz0 : z = 0 := (pow_eq_zero hz)
      simp [hz0]
    · exact h z hz
end RedundantStates

section CharacteristicSchur
variable {K n d s : Type*} [CommRing K]
variable [Fintype n] [Fintype d] [Fintype s]
variable [DecidableEq n] [DecidableEq d] [DecidableEq s]

/-- Schur-complement identity for the actual interconnection blocks.
`P = lambda I - A`, `Q = lambda I - S`; no feedback coupling is omitted. -/
theorem phase_closure_schur
    (P : Matrix n n K) [Invertible P]
    (B : Matrix n s K) (C : Matrix s n K) (D : Matrix s s K)
    (E : Matrix d s K) (F : Matrix s d K) (Q : Matrix d d K) :
    (Matrix.fromBlocks P (-(B * F)) (-(E * C)) (Q - E * D * F)).det =
      P.det * (Q - E * (D + C * ⅟ P * B) * F).det := by
  rw [Matrix.det_fromBlocks₁₁]
  congr 2
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Matrix determinant lemma for the delay feedback, allowing arbitrary
input/output dimension. It specializes to a scalar determinant for SISO. -/
theorem feedback_determinant
    (Q : Matrix d d K) [Invertible Q]
    (E : Matrix d s K) (T : Matrix s s K) (F : Matrix s d K) :
    (Q - E * T * F).det =
      Q.det * (1 - F * ⅟ Q * E * T).det := by
  have hfactor : Q - E * T * F = Q * (1 - (⅟ Q * E * T) * F) := by
    simp [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hfactor, Matrix.det_mul, Matrix.det_one_sub_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Combining the two exact identities gives the retained realization's
characteristic determinant before the canonical shift identities are inserted. -/
theorem phase_closure_determinant
    (P : Matrix n n K) [Invertible P]
    (B : Matrix n s K) (C : Matrix s n K) (D : Matrix s s K)
    (E : Matrix d s K) (F : Matrix s d K) (Q : Matrix d d K) [Invertible Q] :
    (Matrix.fromBlocks P (-(B * F)) (-(E * C)) (Q - E * D * F)).det =
      P.det * Q.det * (1 - F * ⅟ Q * E * (D + C * ⅟ P * B)).det := by
  rw [phase_closure_schur, feedback_determinant]
  ring
end CharacteristicSchur
/-! Canonical pure-delay realization: all its determinant and resolvent
identities below are derived from its explicit shift entries. -/
section CanonicalDelay

def delayShift (ν : ℕ) : Matrix (Fin ν) (Fin ν) ℂ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

def delayPencil (ν : ℕ) (z : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  z • 1 - delayShift ν

/-- The canonical shift has the required characteristic determinant. -/
theorem delayPencil_det (ν : ℕ) (z : ℂ) :
    (delayPencil ν z).det = z ^ ν := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [delayPencil, delayShift]
  · intro i j hij
    change i < j at hij
    have hs : ¬ i.val = j.val + 1 := by omega
    simp [delayPencil, delayShift, Matrix.one_apply, ne_of_lt hij, hs]

 theorem delayShift_mulVec_zero (ν : ℕ) (v : Fin (ν+1) → ℂ) :
    (delayShift (ν+1) *ᵥ v) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct, delayShift]

theorem delayShift_mulVec_succ (ν : ℕ) (v : Fin (ν+1) → ℂ) (i : Fin ν) :
    (delayShift (ν+1) *ᵥ v) i.succ = v i.castSucc := by
  have hrow : delayShift (ν+1) i.succ = Pi.single i.castSucc 1 := by
    ext j
    simp [delayShift, Pi.single_apply, Fin.ext_iff, eq_comm]
  change delayShift (ν+1) i.succ ⬝ᵥ v = _
  rw [hrow, single_dotProduct, one_mul]

/-- Explicit solution of (z I - S)x = E; each delay coordinate is retained. -/
theorem delayPencil_solution (ν : ℕ) (z : ℂ) (hz : z ≠ 0) :
    delayPencil (ν+1) z *ᵥ (fun i => z⁻¹ ^ (i.val + 1)) = Pi.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [delayPencil, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      delayShift_mulVec_zero, hz]
  · simp only [delayPencil, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      delayShift_mulVec_succ, Fin.val_succ, show j.castSucc.val = j.val from rfl]
    have hne : j.succ ≠ (0 : Fin (ν+1)) := Fin.succ_ne_zero j
    simp only [Pi.single_eq_of_ne hne]
    rw [pow_succ]
    field_simp
    ring

/-- Exact first-to-last transfer through every coordinate of the canonical shift. -/
theorem delayPencil_inverse_entry (ν : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (delayPencil (ν+1) z)⁻¹ (Fin.last ν) 0 = z⁻¹ ^ (ν+1) := by
  have hdet : IsUnit (delayPencil (ν+1) z).det := by
    rw [delayPencil_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)
  have hv := congrArg (fun v => (delayPencil (ν+1) z)⁻¹ *ᵥ v)
    (delayPencil_solution ν z hz)
  dsimp only at hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hv
  have hv' := congrFun hv (Fin.last ν)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv'.symm
end CanonicalDelay

section RetainedCharacteristic
variable {n : Type*} [Fintype n] [DecidableEq n]

 def delayInput (ν : ℕ) : Matrix (Fin (ν+1)) Unit ℂ :=
  Matrix.replicateCol Unit (Pi.single 0 1)
 def delayOutput (ν : ℕ) : Matrix Unit (Fin (ν+1)) ℂ :=
  Matrix.replicateRow Unit (Pi.single (Fin.last ν) 1)

/-- The actual retained state matrix, with a nonempty canonical delay. -/
def retainedClosure (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) (ν : ℕ) :
    Matrix (n ⊕ Fin (ν+1)) (n ⊕ Fin (ν+1)) ℂ :=
  Matrix.fromBlocks A (B * delayOutput ν) (delayInput ν * C)
    (delayShift (ν+1) + delayInput ν * D * delayOutput ν)

/-- The uncancelled numerator from the retained realization. -/
def phaseNumerator (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) : ℂ[X] :=
  Polynomial.C (D () ()) * A.charpoly +
    (C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C) () ()

theorem map_charmatrix_eval (A : Matrix n n ℂ) (z : ℂ) :
    (Polynomial.evalRingHom z).mapMatrix A.charmatrix = z • 1 - A := by
  ext i j
  by_cases h : i = j <;>
    simp [h, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]

theorem charpoly_eval (A : Matrix n n ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • 1 - A).det := by
  change (Polynomial.evalRingHom z) A.charmatrix.det = _
  rw [RingHom.map_det, map_charmatrix_eval]

theorem phaseNumerator_eval (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) (z : ℂ) :
    (phaseNumerator A B C D).eval z =
      D () () * (z • 1 - A).det + (C * (z • 1 - A).adjugate * B) () () := by
  rw [phaseNumerator, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, charpoly_eval]
  congr 1
  have hmap : (Polynomial.evalRingHom z).mapMatrix
      (C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C) =
      C * (z • 1 - A).adjugate * B := by
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
    have hadj : A.charmatrix.adjugate.map (Polynomial.evalRingHom z) =
        (z • 1 - A).adjugate := by
      change (Polynomial.evalRingHom z).mapMatrix A.charmatrix.adjugate = _
      rw [RingHom.map_adjugate, map_charmatrix_eval]
    have hC : (C.map Polynomial.C).map (Polynomial.evalRingHom z) = C := by
      ext i j
      simp
    have hB : (B.map Polynomial.C).map (Polynomial.evalRingHom z) = B := by
      ext i j
      simp
    rw [hadj, hC, hB]
  exact congrArg (fun M => M () ()) hmap

theorem canonical_delay_resolvent (ν : ℕ) (z : ℂ) (hz : z ≠ 0) :
    delayOutput ν * (delayPencil (ν+1) z)⁻¹ * delayInput ν =
      Matrix.of (fun (_ _ : Unit) => z⁻¹ ^ (ν+1)) := by
  ext i j
  simp [delayOutput, delayInput, Matrix.mul_apply, Pi.single_apply,
    delayPencil_inverse_entry ν z hz]

theorem retainedClosure_pencil (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) (ν : ℕ) (z : ℂ) :
    z • 1 - retainedClosure A B C D ν =
      Matrix.fromBlocks (z • 1 - A) (-(B * delayOutput ν)) (-(delayInput ν * C))
        (delayPencil (ν+1) z - delayInput ν * D * delayOutput ν) := by
  ext (i|i) (j|j) <;> simp [retainedClosure, delayPencil, Matrix.one_apply, sub_add_eq_sub_sub]

theorem singleton_feedback_det (a : ℂ) (T : Matrix Unit Unit ℂ) :
    (1 - (Matrix.of (fun (_ _ : Unit) => a)) * T).det = 1 - a * T () () := by
  simp [Matrix.det_unique, Matrix.mul_apply]

/-- The retained characteristic determinant at every regular resolvent point.
All canonical-delay identities have been proved from explicit entries above. -/
theorem retainedClosure_charpoly_eval_regular (A : Matrix n n ℂ)
    (B : Matrix n Unit ℂ) (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ)
    (ν : ℕ) (z : ℂ) (hz : z ≠ 0) (hp : A.charpoly.eval z ≠ 0) :
    (retainedClosure A B C D ν).charpoly.eval z =
      z ^ (ν+1) * A.charpoly.eval z - (phaseNumerator A B C D).eval z := by
  have hP : (z • (1 : Matrix n n ℂ) - A).det ≠ 0 := by
    rwa [charpoly_eval] at hp
  letI := Matrix.invertibleOfIsUnitDet (z • (1 : Matrix n n ℂ) - A)
    (isUnit_iff_ne_zero.mpr hP)
  letI := Matrix.invertibleOfIsUnitDet (delayPencil (ν+1) z)
    (isUnit_iff_ne_zero.mpr (by rw [delayPencil_det]; exact pow_ne_zero _ hz))
  rw [charpoly_eval, retainedClosure_pencil, phase_closure_determinant]
  simp only [Matrix.invOf_eq_nonsing_inv]
  rw [canonical_delay_resolvent ν z hz, delayPencil_det, singleton_feedback_det,
    charpoly_eval, phaseNumerator_eval]
  have hinv : (C * (z • (1 : Matrix n n ℂ) - A)⁻¹ * B) () () =
      (z • (1 : Matrix n n ℂ) - A).det⁻¹ *
        (C * (z • (1 : Matrix n n ℂ) - A).adjugate * B) () () := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.add_apply]
  rw [hinv]
  simp only [inv_pow]
  have hZ := pow_ne_zero (ν + 1) hz
  generalize z ^ (ν + 1) = Z at hZ ⊢
  field_simp [hP, hZ] <;> ring

/-- Proposition 5.5: the exact polynomial identity for an arbitrary retained
SISO realization and every positive canonical delay. No pole-zero factor is
cancelled. Polynomial equality includes z=0 and eigenvalues of A. -/
theorem retainedClosure_charpoly (A : Matrix n n ℂ)
    (B : Matrix n Unit ℂ) (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) (ν : ℕ) :
    (retainedClosure A B C D ν).charpoly =
      X ^ (ν+1) * A.charpoly - phaseNumerator A B C D := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hf : ({0} ∪ {z : ℂ | A.charpoly.IsRoot z}).Finite :=
    (Set.finite_singleton 0).union
      (Polynomial.finite_setOf_isRoot A.charpoly_monic.ne_zero)
  apply hf.infinite_compl.mono
  intro z hz
  have hz0 : z ≠ 0 := by
    intro he
    exact hz (Or.inl he)
  have hp : A.charpoly.eval z ≠ 0 := by
    intro he
    exact hz (Or.inr he)
  simpa using retainedClosure_charpoly_eval_regular A B C D ν z hz0 hp

/-- Properness is derived from the uncancelled realization, not assumed.
The one-delay characteristic identity and monicity cancel the leading terms. -/
theorem phaseNumerator_natDegree_le (A : Matrix n n ℂ)
    (B : Matrix n Unit ℂ) (C : Matrix Unit n ℂ) (D : Matrix Unit Unit ℂ) :
    (phaseNumerator A B C D).natDegree ≤ A.charpoly.natDegree := by
  by_cases hn : phaseNumerator A B C D = 0
  · simp [hn]
  have hnum : phaseNumerator A B C D =
      X * A.charpoly - (retainedClosure A B C D 0).charpoly := by
    rw [retainedClosure_charpoly]
    simp
  have hm : (X * A.charpoly).Monic := Polynomial.monic_X.mul A.charpoly_monic
  have hdeg : (X * A.charpoly).degree = (retainedClosure A B C D 0).charpoly.degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Matrix.charpoly_degree_eq_dim]
    simp [Polynomial.natDegree_X_mul A.charpoly_monic.ne_zero]
  have hlc : (X * A.charpoly).leadingCoeff =
      (retainedClosure A B C D 0).charpoly.leadingCoeff := by
    rw [hm.leadingCoeff, (retainedClosure A B C D 0).charpoly_monic.leadingCoeff]
  have hlt := Polynomial.degree_sub_lt hdeg hm.ne_zero hlc
  rw [← hnum, Polynomial.degree_eq_natDegree hm.ne_zero] at hlt
  have hb : (phaseNumerator A B C D).natDegree < A.charpoly.natDegree + 1 := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    simpa [Polynomial.natDegree_X_mul A.charpoly_monic.ne_zero] using hlt
  omega

end RetainedCharacteristic
end Article15
end
end CombinedSource1

/-! Source module C2.Boundary -/
section CombinedSource2

/-! Exact complex-algebra part of the general unit-circle boundary theorem.
Root-count constancy and finite real-root isolation are distinct obligations. -/

namespace C2

theorem feedback_zero_iff_complex_gain (H N : ℂ) (k : ℝ) (hN : N ≠ 0) :
    H + (k : ℂ) * N = 0 ↔ (k : ℂ) = -H / N := by
  constructor
  · intro h
    apply (eq_div_iff hN).mpr
    linear_combination h
  · intro h
    have hm := (eq_div_iff hN).mp h
    linear_combination hm

theorem feedback_zero_iff_real_gain (H N : ℂ) (k : ℝ) (hN : N ≠ 0) :
    H + (k : ℂ) * N = 0 ↔
      k = (-H / N).re ∧ (-H / N).im = 0 := by
  rw [feedback_zero_iff_complex_gain H N k hN, Complex.ext_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, eq_comm (a := (0 : ℝ))]

theorem negative_quotient_re (H N : ℂ) :
    (-H / N).re = -(H * star N).re / Complex.normSq N := by
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  ring

theorem negative_quotient_im (H N : ℂ) :
    (-H / N).im = -(H * star N).im / Complex.normSq N := by
  simp [Complex.div_im, Complex.mul_re, Complex.mul_im]
  ring

theorem feedback_zero_iff_cross_product (H N : ℂ) (k : ℝ) (hN : N ≠ 0) :
    H + (k : ℂ) * N = 0 ↔
      k = -(H * star N).re / Complex.normSq N ∧ (H * star N).im = 0 := by
  rw [feedback_zero_iff_real_gain H N k hN, negative_quotient_re,
    negative_quotient_im]
  have hn : Complex.normSq N ≠ 0 := (Complex.normSq_pos.mpr hN).ne'
  simp only [div_eq_zero_iff, hn, or_false, neg_eq_zero]

def UnitCircleRoot (H N : ℂ → ℂ) (k : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ H z + (k : ℂ) * N z = 0

theorem unitCircleRoot_iff_boundary (H N : ℂ → ℂ) (k : ℝ)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → N z = 0 → H z ≠ 0) :
    UnitCircleRoot H N k ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ N z ≠ 0 ∧
        k = -(H z * star (N z)).re / Complex.normSq (N z) ∧
        (H z * star (N z)).im = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hn : N z ≠ 0 := by
      intro hn
      have hh : H z = 0 := by simpa [hn] using he
      exact hc z hz hn hh
    exact ⟨z, hz, hn, (feedback_zero_iff_cross_product (H z) (N z) k hn).mp he⟩
  · rintro ⟨z, hz, hn, hk, hi⟩
    exact ⟨z, hz, (feedback_zero_iff_cross_product (H z) (N z) k hn).mpr ⟨hk, hi⟩⟩

end C2
end CombinedSource2

/-! Source module C2.NGammaRootCountBridge -/
section CombinedSource3

/-! An elementary polynomial argument principle, built from its actual complex
roots. Each root strictly inside the unit circle contributes one turn; roots
outside contribute zero turns. Multiplicity is retained by the root list. -/
noncomputable section
open scoped BigOperators
open Set Complex Polynomial
namespace C2.NGamma.RootCountBridge

def circle (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem circle_ne_zero (t : ℝ) : circle t ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem norm_circle (t : ℝ) : ‖circle t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
@[simp] theorem circle_zero : circle 0 = 1 := by simp [circle]
@[simp] theorem circle_two_pi : circle (2 * Real.pi) = 1 := by
  simpa [circle] using Complex.exp_two_pi_mul_I

theorem continuous_circle : Continuous circle := by unfold circle; fun_prop

def innerFactor (a : ℂ) (t : ℝ) : ℂ := 1 - a / circle t
def outerFactor (a : ℂ) (t : ℝ) : ℂ := 1 - circle t / a

theorem innerFactor_re_pos {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    0 < (innerFactor a t).re := by
  have h := Complex.re_le_norm (a / circle t)
  simp only [norm_div, norm_circle, div_one] at h
  simp only [innerFactor, sub_re, one_re]
  linarith

theorem outerFactor_re_pos {a : ℂ} (ha : 1 < ‖a‖) (t : ℝ) :
    0 < (outerFactor a t).re := by
  have h := Complex.re_le_norm (circle t / a)
  simp only [norm_div, norm_circle] at h
  have hn : 1 / ‖a‖ < 1 := (div_lt_one (by positivity)).2 ha
  simp only [outerFactor, sub_re, one_re]
  linarith

theorem factor_inner (a : ℂ) (t : ℝ) :
    circle t - a = circle t * innerFactor a t := by
  unfold innerFactor
  field_simp [circle_ne_zero]

theorem factor_outer {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    circle t - a = (-a) * outerFactor a t := by
  unfold outerFactor
  field_simp
  ring

def linearAngle (a : ℂ) (t : ℝ) : ℝ :=
  if ‖a‖ < 1 then t + Complex.arg (innerFactor a t)
  else Complex.arg (-a) + Complex.arg (outerFactor a t)

theorem continuous_linearAngle {a : ℂ} (ha : ‖a‖ ≠ 1) :
    Continuous (linearAngle a) := by
  change Continuous (fun t => linearAngle a t)
  by_cases hi : ‖a‖ < 1
  · simp only [linearAngle, if_pos hi]
    apply continuous_id.add
    apply continuous_iff_continuousAt.2
    intro t
    apply (Complex.continuousAt_arg (Or.inl (innerFactor_re_pos hi t))).comp
    unfold innerFactor
    exact (continuous_const.sub (continuous_const.div continuous_circle circle_ne_zero)).continuousAt
  · have ho : 1 < ‖a‖ := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm ha)
    simp only [linearAngle, if_neg hi]
    apply continuous_const.add
    apply continuous_iff_continuousAt.2
    intro t
    apply (Complex.continuousAt_arg (Or.inl (outerFactor_re_pos ho t))).comp
    unfold outerFactor
    exact (continuous_const.sub (continuous_circle.div_const a)).continuousAt

theorem polar_inner (a : ℂ) (t : ℝ) :
    circle t - a = (‖circle t - a‖ : ℂ) *
      Complex.exp (((t + Complex.arg (innerFactor a t) : ℝ) : ℂ) * Complex.I) := by
  have hn : ‖circle t - a‖ = ‖innerFactor a t‖ := by
    rw [factor_inner, norm_mul, norm_circle, one_mul]
  rw [hn, Complex.ofReal_add, add_mul, Complex.exp_add]
  change circle t - a = (‖innerFactor a t‖ : ℂ) *
    (circle t * Complex.exp ((Complex.arg (innerFactor a t) : ℂ) * Complex.I))
  calc
    circle t - a = circle t * innerFactor a t := factor_inner a t
    _ = circle t * ((‖innerFactor a t‖ : ℂ) *
        Complex.exp ((Complex.arg (innerFactor a t) : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by ring

theorem polar_outer {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    circle t - a = (‖circle t - a‖ : ℂ) *
      Complex.exp (((Complex.arg (-a) + Complex.arg (outerFactor a t) : ℝ) : ℂ) * Complex.I) := by
  have hn : ‖circle t - a‖ = ‖-a‖ * ‖outerFactor a t‖ := by
    rw [factor_outer ha, norm_mul]
  rw [hn, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  calc
    circle t - a = (-a) * outerFactor a t := factor_outer ha t
    _ = ((‖-a‖ : ℂ) * Complex.exp ((Complex.arg (-a) : ℂ) * Complex.I)) *
        ((‖outerFactor a t‖ : ℂ) *
          Complex.exp ((Complex.arg (outerFactor a t) : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by ring

theorem polar_linear {a : ℂ} (_ha : ‖a‖ ≠ 1) (t : ℝ) :
    circle t - a = (‖circle t - a‖ : ℂ) *
      Complex.exp ((linearAngle a t : ℂ) * Complex.I) := by
  by_cases hi : ‖a‖ < 1
  · simpa only [linearAngle, if_pos hi] using polar_inner a t
  · have ha0 : a ≠ 0 := by intro h; simp [h] at hi
    simpa only [linearAngle, if_neg hi] using polar_outer ha0 t

theorem linearAngle_increment (a : ℂ) :
    linearAngle a (2 * Real.pi) - linearAngle a 0 =
      if ‖a‖ < 1 then 2 * Real.pi else 0 := by
  by_cases hi : ‖a‖ < 1
  · simp [linearAngle, hi, innerFactor]
  · simp [linearAngle, hi, outerFactor]

def rootsAngle : List ℂ → ℝ → ℝ
  | [], _ => 0
  | a :: roots, t => linearAngle a t + rootsAngle roots t

def factors (roots : List ℂ) (t : ℝ) : ℂ :=
  (roots.map (fun a => circle t - a)).prod

def insideCount (roots : List ℂ) : ℕ :=
  (roots.filter (fun a => ‖a‖ < 1)).length

theorem continuous_rootsAngle (roots : List ℂ)
    (hroots : ∀ a ∈ roots, ‖a‖ ≠ 1) : Continuous (rootsAngle roots) := by
  induction roots with
  | nil => exact continuous_const
  | cons a roots ih =>
    exact (continuous_linearAngle (hroots a (by simp))).add
      (ih (fun z hz => hroots z (by simp [hz])))

theorem polar_roots (roots : List ℂ)
    (hroots : ∀ a ∈ roots, ‖a‖ ≠ 1) (t : ℝ) :
    factors roots t = (‖factors roots t‖ : ℂ) *
      Complex.exp ((rootsAngle roots t : ℂ) * Complex.I) := by
  induction roots with
  | nil => simp [rootsAngle, factors]
  | cons a roots ih =>
    have ha := polar_linear (hroots a (by simp)) t
    have hr := ih (fun z hz => hroots z (by simp [hz]))
    simp only [rootsAngle, factors, List.map_cons, List.prod_cons]
    change (circle t - a) * factors roots t = _
    rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    calc
      (circle t - a) * factors roots t =
        ((‖circle t - a‖ : ℂ) * Complex.exp ((linearAngle a t : ℂ) * I)) *
        ((‖factors roots t‖ : ℂ) * Complex.exp ((rootsAngle roots t : ℂ) * I)) := by
          rw [← ha, ← hr]
      _ = _ := by unfold factors; ring

theorem rootsAngle_increment (roots : List ℂ) :
    rootsAngle roots (2 * Real.pi) - rootsAngle roots 0 =
      (insideCount roots : ℝ) * (2 * Real.pi) := by
  induction roots with
  | nil => simp [rootsAngle, insideCount]
  | cons a roots ih =>
    have ha := linearAngle_increment a
    by_cases hi : ‖a‖ < 1
    · simp [rootsAngle, insideCount, List.filter_cons, hi] at *
      linarith
    · simp [rootsAngle, insideCount, List.filter_cons, hi] at *
      linarith

def polynomialAngle (p : Polynomial ℂ) (t : ℝ) : ℝ :=
  Complex.arg p.leadingCoeff + rootsAngle p.roots.toList t

def countInside (p : Polynomial ℂ) : ℕ := insideCount p.roots.toList

theorem eval_eq_factors (p : Polynomial ℂ) (t : ℝ) :
    p.eval (circle t) = p.leadingCoeff * factors p.roots.toList t := by
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p)]
  congr 1
  have hm : (↑(p.roots.toList.map (fun a => circle t - a)) : Multiset ℂ) =
      p.roots.map (fun a => circle t - a) := by
        rw [← Multiset.map_coe, Multiset.coe_toList]
  exact (congrArg Multiset.prod hm).symm

theorem polynomial_polar (p : Polynomial ℂ)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) (t : ℝ) :
    p.eval (circle t) = (‖p.eval (circle t)‖ : ℂ) *
      Complex.exp ((polynomialAngle p t : ℂ) * Complex.I) := by
  have hr := polar_roots p.roots.toList (fun a ha => hroots a (by simpa using ha)) t
  rw [eval_eq_factors, norm_mul, Complex.ofReal_mul]
  simp only [polynomialAngle, Complex.ofReal_add, add_mul, Complex.exp_add]
  calc
    p.leadingCoeff * factors p.roots.toList t =
      ((‖p.leadingCoeff‖ : ℂ) * Complex.exp ((Complex.arg p.leadingCoeff : ℂ) * I)) *
      ((‖factors p.roots.toList t‖ : ℂ) *
        Complex.exp ((rootsAngle p.roots.toList t : ℂ) * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, ← hr]
    _ = _ := by ring

theorem continuous_polynomialAngle (p : Polynomial ℂ)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) : Continuous (polynomialAngle p) := by
  exact continuous_const.add
    (continuous_rootsAngle p.roots.toList (fun a ha => hroots a (by simpa using ha)))

theorem polynomialAngle_increment (p : Polynomial ℂ) :
    polynomialAngle p (2 * Real.pi) - polynomialAngle p 0 =
      (countInside p : ℝ) * (2 * Real.pi) := by
  simp only [polynomialAngle, countInside]
  linarith [rootsAngle_increment p.roots.toList]

theorem argument_difference_constant {s : Set ℝ} (hs : IsPreconnected s)
    {α β : ℝ → ℝ} (hα : ContinuousOn α s) (hβ : ContinuousOn β s)
    (he : ∀ t ∈ s, Complex.exp ((α t : ℂ) * I) =
      Complex.exp ((β t : ℂ) * I)) {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) :
    α u - β u = α v - β v := by
  let f : ℝ → ℂ := fun t =>
    (((α t : ℂ) * I) - ((β t : ℂ) * I)) / (2 * Real.pi * I)
  have hc : ContinuousOn f s := by
    exact (((Complex.continuous_ofReal.comp_continuousOn hα).mul continuousOn_const).sub
      ((Complex.continuous_ofReal.comp_continuousOn hβ).mul continuousOn_const)).div_const _
  have hden : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hr : f '' s ⊆ Set.range ((↑) : ℤ → ℂ) := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he t ht)
    refine ⟨k, ?_⟩
    dsimp [f]
    rw [hk]
    field_simp <;> ring
  have hd : IsTotallyDisconnected (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isometry_intCast.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hf := hd (f '' s) hr (hs.image f hc)
  have huv : f u = f v := hf ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  have hmul := (div_left_inj' hden).mp huv
  have him := congrArg Complex.im hmul
  simpa using him

theorem eval_circle_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) (t : ℝ) : p.eval (circle t) ≠ 0 := by
  intro hz
  have hm : circle t ∈ p.roots := (Polynomial.mem_roots hp).2 hz
  exact hroots (circle t) hm (norm_circle t)

/-- The ordinary argument principle for a complex polynomial, proved directly
from its factorization. This theorem counts actual roots with multiplicity. -/
theorem polynomial_argument_principle {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) {α : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 (2 * Real.pi)))
    (hpolar : ∀ t ∈ Set.Icc 0 (2 * Real.pi), p.eval (circle t) =
      (‖p.eval (circle t)‖ : ℂ) * Complex.exp ((α t : ℂ) * I)) :
    α (2 * Real.pi) - α 0 = (countInside p : ℝ) * (2 * Real.pi) := by
  have he : ∀ t ∈ Set.Icc 0 (2 * Real.pi), Complex.exp ((α t : ℂ) * I) =
      Complex.exp ((polynomialAngle p t : ℂ) * I) := by
    intro t ht
    have hn : (‖p.eval (circle t)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr (eval_circle_ne_zero hp hroots t))
    apply mul_left_cancel₀ hn
    exact (hpolar t ht).symm.trans (polynomial_polar p hroots t)
  have h0 : 0 ∈ Set.Icc 0 (2 * Real.pi) := by constructor <;> nlinarith [Real.pi_pos]
  have h1 : 2 * Real.pi ∈ Set.Icc 0 (2 * Real.pi) := by constructor <;> nlinarith [Real.pi_pos]
  have hc := argument_difference_constant isPreconnected_Icc hα
    (continuous_polynomialAngle p hroots).continuousOn he h1 h0
  linarith [polynomialAngle_increment p]

end C2.NGamma.RootCountBridge
end
end CombinedSource3

/-! Source module C2.NGammaRootCountReal -/
section CombinedSource4

/-! The real-coefficient, upper-semicircle form of the polynomial argument
principle. The conjugate symmetry doubles the argument increment. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open Set Complex Polynomial
namespace C2.NGamma.RootCountBridge

theorem circle_reflect (t : ℝ) : circle (2 * Real.pi - t) = conj (circle t) := by
  unfold circle
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_div]
  rw [← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp

theorem polynomial_reflected_polar {p : Polynomial ℂ}
    (hconj : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z))
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) (t : ℝ) :
    p.eval (circle t) = (‖p.eval (circle t)‖ : ℂ) *
      Complex.exp (((-polynomialAngle p (2 * Real.pi - t) : ℝ) : ℂ) * I) := by
  have hp := polynomial_polar p hroots (2 * Real.pi - t)
  rw [circle_reflect, hconj] at hp
  have hc := congrArg conj hp
  simpa only [Complex.conj_conj, map_mul, Complex.conj_ofReal,
    Complex.norm_conj, ← Complex.exp_conj, map_mul, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul] using hc

theorem polynomialAngle_half_increment {p : Polynomial ℂ} (hp : p ≠ 0)
    (hconj : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z))
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) :
    polynomialAngle p Real.pi - polynomialAngle p 0 =
      (countInside p : ℝ) * Real.pi := by
  let β : ℝ → ℝ := fun t => -polynomialAngle p (2 * Real.pi - t)
  have hβ : Continuous β := by
    exact ((continuous_polynomialAngle p hroots).comp (continuous_const.sub continuous_id)).neg
  have he : ∀ t ∈ (Set.univ : Set ℝ),
      Complex.exp ((polynomialAngle p t : ℂ) * I) = Complex.exp ((β t : ℂ) * I) := by
    intro t ht
    have hn : (‖p.eval (circle t)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr (eval_circle_ne_zero hp hroots t))
    apply mul_left_cancel₀ hn
    exact (polynomial_polar p hroots t).symm.trans (polynomial_reflected_polar hconj hroots t)
  have hc := argument_difference_constant isPreconnected_univ
    (continuous_polynomialAngle p hroots).continuousOn hβ.continuousOn he
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ Real.pi)
  dsimp [β] at hc
  have hm : 2 * Real.pi - Real.pi = Real.pi := by ring
  simp only [sub_zero, hm, sub_neg_eq_add] at hc
  linarith [polynomialAngle_increment p]

/-- An upper-half-circle argument lift counts the actual interior roots of a
real-coefficient polynomial, including multiplicities. -/
theorem polynomial_argument_principle_half {p : Polynomial ℂ} (hp : p ≠ 0)
    (hconj : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z))
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) {α : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 Real.pi))
    (hpolar : ∀ t ∈ Set.Icc 0 Real.pi, p.eval (circle t) =
      (‖p.eval (circle t)‖ : ℂ) * Complex.exp ((α t : ℂ) * I)) :
    α Real.pi - α 0 = (countInside p : ℝ) * Real.pi := by
  have he : ∀ t ∈ Set.Icc 0 Real.pi, Complex.exp ((α t : ℂ) * I) =
      Complex.exp ((polynomialAngle p t : ℂ) * I) := by
    intro t ht
    have hn : (‖p.eval (circle t)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr (eval_circle_ne_zero hp hroots t))
    apply mul_left_cancel₀ hn
    exact (hpolar t ht).symm.trans (polynomial_polar p hroots t)
  have hc := argument_difference_constant isPreconnected_Icc hα
    (continuous_polynomialAngle p hroots).continuousOn he
    (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨le_of_lt Real.pi_pos, le_rfl⟩)
    (show 0 ∈ Set.Icc 0 Real.pi from ⟨le_rfl, le_of_lt Real.pi_pos⟩)
  linarith [polynomialAngle_half_increment hp hconj hroots]

end C2.NGamma.RootCountBridge
end
end CombinedSource4

/-! Source module C2.NGammaPolynomial -/
section CombinedSource5

/-! Actual complex characteristic polynomials of positive cascades.
These statements use complex roots and do not replace Schur stability by a
phase inequality or an assumed root count. -/

noncomputable section
open scoped BigOperators
open Polynomial

namespace C2.NGamma.PolynomialModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def q (x : ℝ) : Polynomial ℂ :=
  C (((1 + x) / 2 : ℝ) : ℂ) * X + C (((1 - x) / 2 : ℝ) : ℂ)

def factor (r x : ℝ) : Polynomial ℂ := X - 1 + C (r : ℂ) * q x

def characteristic (r x : ι → ℝ) (d : ℕ) (b : ℝ) : Polynomial ℂ :=
  X ^ d * ∏ i, factor (r i) (x i) + C (b : ℂ) * ∏ i, q (x i)

def SchurStable (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1

theorem q_eval (x : ℝ) (z : ℂ) :
    (q x).eval z = ((1 + (x : ℂ)) * z + 1 - x) / 2 := by
  simp only [q, eval_add, eval_mul, eval_C, eval_X]
  push_cast
  ring

theorem factor_eval (r x : ℝ) (z : ℂ) :
    (factor r x).eval z = z - 1 + r * (q x).eval z := by
  simp [factor]

theorem q_eval_one (x : ℝ) : (q x).eval 1 = 1 := by
  rw [q_eval]
  ring

theorem q_eval_neg_one (x : ℝ) : (q x).eval (-1) = -(x : ℂ) := by
  rw [q_eval]
  ring

theorem factor_eval_one (r x : ℝ) : (factor r x).eval 1 = (r : ℂ) := by
  rw [factor_eval, q_eval_one]
  ring

theorem factor_eval_neg_one (r x : ℝ) :
    (factor r x).eval (-1) = -(2 + (r : ℂ) * x) := by
  rw [factor_eval, q_eval_neg_one]
  ring

theorem characteristic_eval_one (r x : ι → ℝ) (d : ℕ) (b : ℝ) :
    (characteristic r x d b).eval 1 = (∏ i, (r i : ℂ)) + b := by
  simp [characteristic, eval_prod, factor_eval_one, q_eval_one]

theorem characteristic_eval_neg_one (r x : ι → ℝ) (d : ℕ) (b : ℝ) :
    (characteristic r x d b).eval (-1) =
      (-1 : ℂ) ^ (d + Fintype.card ι) * ∏ i, (2 + (r i : ℂ) * x i) +
      b * (-1 : ℂ) ^ Fintype.card ι * ∏ i, (x i : ℂ) := by
  simp only [characteristic, eval_add, eval_mul, eval_pow, eval_X, eval_prod,
    eval_C, factor_eval_neg_one, q_eval_neg_one]
  rw [Finset.prod_neg, Finset.prod_neg]
  simp only [Finset.card_univ]
  rw [pow_add]
  ring

theorem q_factor_no_common_root (r x : ℝ) (z : ℂ)
    (hq : (q x).eval z = 0) : (factor r x).eval z ≠ 0 := by
  intro hd
  rw [factor_eval, hq] at hd
  have hz : z = 1 := by linear_combination hd
  rw [hz, q_eval_one] at hq
  exact one_ne_zero hq

theorem factor_root_formula {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    {z : ℂ} (hz : (factor r x).eval z = 0) :
    z = (((1 - r * (1 - x) / 2) / (1 + r * (1 + x) / 2) : ℝ) : ℂ) := by
  have ha : 0 < 1 + r * (1 + x) / 2 := by positivity
  have hn : (1 + (r : ℂ) * (1 + x) / 2) ≠ 0 := by
    exact_mod_cast ne_of_gt ha
  rw [factor_eval, q_eval] at hz
  push_cast
  apply (eq_div_iff hn).2
  linear_combination hz

theorem factor_schur {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    SchurStable (factor r x) := by
  intro z hz
  rw [factor_root_formula hr hx hz, Complex.norm_real]
  have ha : 0 < 1 + r * (1 + x) / 2 := by positivity
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ ha).2
    nlinarith [mul_nonneg (le_of_lt hr) hx]
  · apply (div_lt_iff₀ ha).2
    linarith

theorem zero_gain_schur {r x : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hx : ∀ i, 0 ≤ x i) (d : ℕ) : SchurStable (characteristic r x d 0) := by
  intro z hz
  have h : z ^ d * ∏ i, (factor (r i) (x i)).eval z = 0 := by
    simpa [characteristic, eval_prod] using hz
  rcases mul_eq_zero.mp h with hpow | hprod
  · have hz0 : z = 0 := pow_eq_zero hpow
    simp [hz0]
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact factor_schur (hr i) (hx i) z hi

theorem one_not_root {r x : ι → ℝ} (hr : ∀ i, 0 < r i)
    (d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (characteristic r x d b).eval 1 ≠ 0 := by
  rw [characteristic_eval_one]
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hn : (∏ i, r i) + b ≠ 0 := ne_of_gt (by linarith)
  exact_mod_cast hn

theorem endpoint_is_root {r x : ι → ℝ} (hx : ∀ i, x i ≠ 0) :
    (characteristic r x 1 (∏ i, (r i + 2 / x i))).eval (-1) = 0 := by
  rw [characteristic_eval_neg_one]
  have hprod : ((∏ i, (r i + 2 / x i) : ℝ) : ℂ) * ∏ i, (x i : ℂ) =
      ∏ i, (2 + (r i : ℂ) * x i) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hn : (x i : ℂ) ≠ 0 := by exact_mod_cast hx i
    field_simp
    ring
  rw [pow_add]
  simp only [pow_one]
  calc
    (-1 : ℂ) * (-1) ^ Fintype.card ι * (∏ i, (2 + (r i : ℂ) * x i)) +
        (↑(∏ i, (r i + 2 / x i))) * (-1) ^ Fintype.card ι * (∏ i, (x i : ℂ)) =
      (-1) ^ Fintype.card ι *
        (- (∏ i, (2 + (r i : ℂ) * x i)) +
          (↑(∏ i, (r i + 2 / x i))) * ∏ i, (x i : ℂ)) := by ring
    _ = 0 := by rw [hprod]; ring

end C2.NGamma.PolynomialModel
end
end CombinedSource5

/-! Source module C2.NGammaRootCountConsequences -/
section CombinedSource6

/-! Actual root counts, Schur stability, and the conjugate symmetry of the
positive-cascade characteristic polynomial. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open Set Complex Polynomial
namespace C2.NGamma.RootCountBridge

def outsideCount (roots : List ℂ) : ℕ :=
  (roots.filter (fun a => 1 < ‖a‖)).length

def countOutside (p : Polynomial ℂ) : ℕ := outsideCount p.roots.toList

theorem count_partition_list (roots : List ℂ)
    (hroots : ∀ a ∈ roots, ‖a‖ ≠ 1) :
    insideCount roots + outsideCount roots = roots.length := by
  induction roots with
  | nil => simp [insideCount, outsideCount]
  | cons a roots ih =>
    have hh : insideCount roots + outsideCount roots = roots.length :=
      ih (fun a ha => hroots a (by simp [ha]))
    have ha := hroots a (by simp)
    by_cases hi : ‖a‖ < 1
    · have ho : ¬ 1 < ‖a‖ := by linarith
      simpa [insideCount, outsideCount, List.filter_cons, hi, ho, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ hh
    · have ho : 1 < ‖a‖ := lt_of_le_of_ne (le_of_not_gt hi) ha.symm
      simpa [insideCount, outsideCount, List.filter_cons, hi, ho, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ hh

theorem count_partition (p : Polynomial ℂ)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) :
    countInside p + countOutside p = p.natDegree := by
  have hh := count_partition_list p.roots.toList (fun a ha => hroots a (by simpa using ha))
  have hd : p.natDegree = p.roots.card := by
    simpa using Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits p)
  simpa [countInside, countOutside, hd] using hh

theorem outsideCount_eq_zero_iff (roots : List ℂ) :
    outsideCount roots = 0 ↔ ∀ a ∈ roots, ‖a‖ ≤ 1 := by
  simp [outsideCount, List.filter_eq_nil_iff, not_lt]

theorem schur_iff_countOutside_zero {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) :
    PolynomialModel.SchurStable p ↔ countOutside p = 0 := by
  rw [countOutside, outsideCount_eq_zero_iff]
  constructor
  · intro hs a ha
    exact le_of_lt (hs a ((Polynomial.mem_roots hp).1 (by simpa using ha)))
  · intro hs z hz
    have hm : z ∈ p.roots := (Polynomial.mem_roots hp).2 hz
    exact lt_of_le_of_ne (hs z (by simpa using hm)) (hroots z hm)

/-- Once a concrete upper-half-circle lift has the manuscript's endpoint
increment, this theorem gives the exterior-root formula with multiplicity. -/
theorem exterior_count_of_upper_argument {p : Polynomial ℂ} (hp : p ≠ 0)
    (hconj : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z))
    (hroots : ∀ a ∈ p.roots, ‖a‖ ≠ 1) {α : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 Real.pi))
    (hpolar : ∀ t ∈ Set.Icc 0 Real.pi, p.eval (circle t) =
      (‖p.eval (circle t)‖ : ℂ) * Complex.exp ((α t : ℂ) * I))
    (m : ℤ) (hend : α Real.pi - α 0 = ((p.natDegree : ℝ) - 2 * m) * Real.pi) :
    (countOutside p : ℤ) = 2 * m := by
  have hi := polynomial_argument_principle_half hp hconj hroots hα hpolar
  have hn := count_partition p hroots
  have hnr : (countInside p : ℝ) + (countOutside p : ℝ) = p.natDegree := by exact_mod_cast hn
  have hi' : (countInside p : ℝ) = (p.natDegree : ℝ) - 2 * m := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    exact hi.symm.trans hend
  have ho : (countOutside p : ℝ) = 2 * m := by linarith
  exact_mod_cast ho

end C2.NGamma.RootCountBridge

namespace C2.NGamma.PolynomialModel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem q_eval_conj (x : ℝ) (z : ℂ) : (q x).eval (conj z) = conj ((q x).eval z) := by
  simp only [q_eval, map_div₀, map_sub, map_add, map_mul, map_one, map_ofNat,
    Complex.conj_ofReal]

theorem factor_eval_conj (r x : ℝ) (z : ℂ) :
    (factor r x).eval (conj z) = conj ((factor r x).eval z) := by
  simp only [factor_eval, q_eval_conj, map_add, map_sub, map_mul, map_one,
    Complex.conj_ofReal]

theorem characteristic_eval_conj (r x : ι → ℝ) (d : ℕ) (b : ℝ) (z : ℂ) :
    (characteristic r x d b).eval (conj z) = conj ((characteristic r x d b).eval z) := by
  simp only [characteristic, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_prod,
    map_add, map_mul, map_pow, map_prod, Complex.conj_ofReal, factor_eval_conj, q_eval_conj]

end C2.NGamma.PolynomialModel
end
end CombinedSource6

/-! Source module C2.GeneralBoundaryRootCount -/
section CombinedSource7

/-!
# Root-count constancy for a general affine polynomial gain family

A local comparison uses the continuous argument of the quotient of nearby
polynomials. Its real part is positive on the circle, so its total argument
increment is zero. Compactness then supplies a gain neighborhood, and local
constancy gives constancy on every preconnected boundary-free gain set.
-/

noncomputable section
open scoped Topology
open Filter Set Complex Polynomial C2.NGamma.RootCountBridge

namespace C2.GeneralBoundary

def BoundaryFree (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0

def gainPolynomial (H N : Polynomial ℂ) (k : ℝ) : Polynomial ℂ :=
  H + C (k : ℂ) * N

theorem boundaryFree_iff_not_unitCircleRoot (H N : Polynomial ℂ) (k : ℝ) :
    BoundaryFree (gainPolynomial H N k) ↔
      ¬ C2.UnitCircleRoot (fun z => H.eval z) (fun z => N.eval z) k := by
  simp only [BoundaryFree, gainPolynomial, eval_add, eval_mul, eval_C,
    C2.UnitCircleRoot, not_exists, not_and]

theorem boundaryFree_ne_zero {p : Polynomial ℂ} (h : BoundaryFree p) : p ≠ 0 := by
  intro hp
  have hn := h 1 (by simp)
  simpa [hp] using hn

theorem boundaryFree_roots {p : Polynomial ℂ} (h : BoundaryFree p) :
    ∀ z ∈ p.roots, ‖z‖ ≠ 1 := by
  intro z hz hnorm
  exact h z hnorm (isRoot_of_mem_roots hz)

theorem quotient_re_pos_of_close {p q : Polynomial ℂ} (hp : BoundaryFree p)
    (hclose : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z - p.eval z‖ < ‖p.eval z‖)
    (z : ℂ) (hz : ‖z‖ = 1) : 0 < (q.eval z / p.eval z).re := by
  have hpn := hp z hz
  have hnorm : ‖(q.eval z - p.eval z) / p.eval z‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hpn)).mpr (hclose z hz)
  have he : q.eval z / p.eval z = 1 + (q.eval z - p.eval z) / p.eval z := by
    field_simp [hpn] <;> ring
  rw [he, Complex.add_re, Complex.one_re]
  have hb := (abs_le.mp (Complex.abs_re_le_norm ((q.eval z - p.eval z) / p.eval z))).1
  linarith

theorem boundaryFree_of_close {p q : Polynomial ℂ} (hp : BoundaryFree p)
    (hclose : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z - p.eval z‖ < ‖p.eval z‖) :
    BoundaryFree q := by
  intro z hz hq
  have h := quotient_re_pos_of_close hp hclose z hz
  simp [hq] at h

/-- A polynomial Rouché comparison on the unit circle, retaining actual root
multiplicities. The proof uses the previously verified polynomial argument
principle, rather than assuming continuity of enumerated roots. -/
theorem countInside_eq_of_close {p q : Polynomial ℂ} (hp : BoundaryFree p)
    (hclose : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z - p.eval z‖ < ‖p.eval z‖) :
    countInside q = countInside p := by
  have hq := boundaryFree_of_close hp hclose
  let r : ℝ → ℂ := fun t => q.eval (circle t) / p.eval (circle t)
  have hr : Continuous r :=
    (q.continuous.comp continuous_circle).div (p.continuous.comp continuous_circle)
      (fun t => hp _ (norm_circle t))
  have hrpos : ∀ t, 0 < (r t).re := fun t =>
    quotient_re_pos_of_close hp hclose _ (norm_circle t)
  have harg : Continuous (fun t => Complex.arg (r t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (Or.inl (hrpos t))).comp hr.continuousAt
  let α : ℝ → ℝ := fun t => polynomialAngle p t + Complex.arg (r t)
  have hα : Continuous α := (continuous_polynomialAngle p (boundaryFree_roots hp)).add harg
  have hfac : ∀ t, q.eval (circle t) = p.eval (circle t) * r t := by
    intro t
    dsimp [r]
    field_simp [hp _ (norm_circle t)]
  have hpolar : ∀ t, q.eval (circle t) = (‖q.eval (circle t)‖ : ℂ) *
      Complex.exp ((α t : ℂ) * Complex.I) := by
    intro t
    rw [hfac t, norm_mul, Complex.ofReal_mul]
    dsimp [α]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    calc
      p.eval (circle t) * r t =
          ((‖p.eval (circle t)‖ : ℂ) * Complex.exp ((polynomialAngle p t : ℂ) * I)) *
          ((‖r t‖ : ℂ) * Complex.exp ((Complex.arg (r t) : ℂ) * I)) := by
        rw [← polynomial_polar p (boundaryFree_roots hp) t, Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by ring
  have hi := polynomial_argument_principle (boundaryFree_ne_zero hq) (boundaryFree_roots hq)
    hα.continuousOn (fun t _ => hpolar t)
  have hend : r (2 * Real.pi) = r 0 := by simp [r]
  dsimp [α] at hi
  rw [hend] at hi
  have hpinc := polynomialAngle_increment p
  have hc : (countInside q : ℝ) = (countInside p : ℝ) := by
    have hpipos : 0 < Real.pi := Real.pi_pos
    nlinarith
  exact_mod_cast hc

theorem gain_eval_sub (H N : Polynomial ℂ) (k k₀ : ℝ) (z : ℂ) :
    (gainPolynomial H N k).eval z - (gainPolynomial H N k₀).eval z =
      ((k - k₀ : ℝ) : ℂ) * N.eval z := by
  simp only [gainPolynomial, eval_add, eval_mul, eval_C, Complex.ofReal_sub]
  ring

/-- Compactness of the circle provides an actual open gain neighborhood on
which both boundary-freeness and the root count persist. -/
theorem local_gain_count (H N : Polynomial ℂ) {k₀ : ℝ}
    (hp : BoundaryFree (gainPolynomial H N k₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℝ, |k - k₀| < ε →
      BoundaryFree (gainPolynomial H N k) ∧
      countInside (gainPolynomial H N k) = countInside (gainPolynomial H N k₀) := by
  let p := gainPolynomial H N k₀
  have hs : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hs.exists_isMinOn hne p.continuous.norm.continuousOn
  have hz₀norm : ‖z₀‖ = 1 := by simpa using hz₀
  have hm : 0 < ‖p.eval z₀‖ := norm_pos_iff.mpr (hp z₀ hz₀norm)
  obtain ⟨M₀, hM₀⟩ := hs.exists_bound_of_continuousOn N.continuous.continuousOn
  let M := max 1 M₀
  have hM : 0 < M + 1 := by dsimp [M]; linarith [le_max_left (1 : ℝ) M₀]
  let ε := ‖p.eval z₀‖ / (M + 1)
  have hε : 0 < ε := div_pos hm hM
  refine ⟨ε, hε, ?_⟩
  intro k hk
  have hclose : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(gainPolynomial H N k).eval z - p.eval z‖ < ‖p.eval z‖ := by
    intro z hz
    have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
    have hNb : ‖N.eval z‖ ≤ M + 1 := by
      have hn := hM₀ z hzs
      have hmax : M₀ ≤ M := le_max_right _ _
      linarith
    rw [gain_eval_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |k - k₀| * ‖N.eval z‖ ≤ |k - k₀| * (M + 1) :=
        mul_le_mul_of_nonneg_left hNb (abs_nonneg _)
      _ < ε * (M + 1) := mul_lt_mul_of_pos_right hk hM
      _ = ‖p.eval z₀‖ := div_mul_cancel₀ _ (ne_of_gt hM)
      _ ≤ ‖p.eval z‖ := hmin hzs
  exact ⟨boundaryFree_of_close hp hclose, countInside_eq_of_close hp hclose⟩

theorem boundaryFree_gains_isOpen (H N : Polynomial ℂ) :
    IsOpen {k : ℝ | BoundaryFree (gainPolynomial H N k)} := by
  apply Metric.isOpen_iff.mpr
  intro k hk
  obtain ⟨ε, hε, he⟩ := local_gain_count H N hk
  refine ⟨ε, hε, ?_⟩
  intro l hl
  exact (he l (by simpa only [Metric.mem_ball, Real.dist_eq] using hl)).1

theorem count_locallyConstant_on (H N : Polynomial ℂ) (S : Set ℝ)
    (hS : ∀ k ∈ S, BoundaryFree (gainPolynomial H N k)) :
    IsLocallyConstant (fun k : S => countInside (gainPolynomial H N k)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  obtain ⟨ε, hε, he⟩ := local_gain_count H N (hS k k.property)
  have ht : ∀ᶠ l : S in 𝓝 k, |(l : ℝ) - k| < ε := by
    have hc : Continuous (fun l : S => |(l : ℝ) - k|) :=
      (continuous_subtype_val.sub continuous_const).abs
    have hn : (fun l : S => |(l : ℝ) - k|) k < ε := by simpa using hε
    exact hc.continuousAt.eventually (gt_mem_nhds hn)
  filter_upwards [ht] with l hl
  exact (he l hl).2

/-- The inside-root count is constant on every preconnected gain set without
a unit-circle zero, including all connected components of the complement of
the finite candidate set. -/
theorem count_constant_on_preconnected (H N : Polynomial ℂ) {S : Set ℝ}
    (hconn : IsPreconnected S) (hS : ∀ k ∈ S, BoundaryFree (gainPolynomial H N k))
    {k l : ℝ} (hk : k ∈ S) (hl : l ∈ S) :
    countInside (gainPolynomial H N k) = countInside (gainPolynomial H N l) := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  exact (count_locallyConstant_on H N S hS).apply_eq_of_preconnectedSpace ⟨k, hk⟩ ⟨l, hl⟩

theorem gainPolynomial_natDegree (H N : Polynomial ℂ)
    (hdeg : N.natDegree < H.natDegree) (k : ℝ) :
    (gainPolynomial H N k).natDegree = H.natDegree := by
  unfold gainPolynomial
  exact natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hdeg)

theorem schur_iff_insideCount_degree {p : Polynomial ℂ} (hp : BoundaryFree p) :
    C2.NGamma.PolynomialModel.SchurStable p ↔ countInside p = p.natDegree := by
  rw [schur_iff_countOutside_zero (boundaryFree_ne_zero hp) (boundaryFree_roots hp)]
  have hc := count_partition p (boundaryFree_roots hp)
  omega

theorem schur_constant_on_preconnected (H N : Polynomial ℂ)
    (hdeg : N.natDegree < H.natDegree) {S : Set ℝ} (hconn : IsPreconnected S)
    (hS : ∀ k ∈ S, BoundaryFree (gainPolynomial H N k))
    {k l : ℝ} (hk : k ∈ S) (hl : l ∈ S) :
    C2.NGamma.PolynomialModel.SchurStable (gainPolynomial H N k) ↔
      C2.NGamma.PolynomialModel.SchurStable (gainPolynomial H N l) := by
  rw [schur_iff_insideCount_degree (hS k hk), schur_iff_insideCount_degree (hS l hl),
    gainPolynomial_natDegree H N hdeg k, gainPolynomial_natDegree H N hdeg l,
    count_constant_on_preconnected H N hconn hS hk hl]

theorem boundaryFree_of_schur {p : Polynomial ℂ}
    (hs : C2.NGamma.PolynomialModel.SchurStable p) : BoundaryFree p := by
  intro z hz he
  have hlt := hs z he
  rw [hz] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

theorem schur_gains_isOpen (H N : Polynomial ℂ)
    (hdeg : N.natDegree < H.natDegree) :
    IsOpen {k : ℝ | C2.NGamma.PolynomialModel.SchurStable (gainPolynomial H N k)} := by
  apply Metric.isOpen_iff.mpr
  intro k hk
  have hkfree := boundaryFree_of_schur hk
  obtain ⟨ε, hε, he⟩ := local_gain_count H N hkfree
  refine ⟨ε, hε, ?_⟩
  intro l hl
  obtain ⟨hlfree, hc⟩ := he l (by simpa only [Metric.mem_ball, Real.dist_eq] using hl)
  change C2.NGamma.PolynomialModel.SchurStable (gainPolynomial H N l)
  rw [schur_iff_insideCount_degree hlfree, hc, gainPolynomial_natDegree H N hdeg l]
  have hkcount := (schur_iff_insideCount_degree hkfree).mp hk
  simpa only [gainPolynomial_natDegree H N hdeg k] using hkcount

theorem boundary_point_not_schur (p : Polynomial ℂ)
    (h : ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval z = 0) :
    ¬ C2.NGamma.PolynomialModel.SchurStable p := by
  rintro hs
  obtain ⟨z, hz, he⟩ := h
  have hn := hs z he
  rw [hz] at hn
  exact (lt_irrefl (1 : ℝ)) hn

end C2.GeneralBoundary
end
end CombinedSource7

/-! Source module Article15.SmallGain -/
section CombinedSource8

/-!
# All-delay small gain, with actual polynomial roots

The polynomial result does not assume internal stability of the closed loop.
It proves Schur stability of its unreduced characteristic polynomial by the
multiplicity-counting Rouché theorem verified in C2. The separate normed-ring
result records precisely the algebraic/analytic part of the reduced RH∞ proof;
identifying a concrete RH∞ algebra remains a separate modelling obligation.
-/
noncomputable section
open Polynomial
open scoped Topology
namespace Article15

abbrev SchurStable := C2.NGamma.PolynomialModel.SchurStable

/-- The retained closure polynomial, with no pole-zero cancellation. -/
def closurePolynomial (p n : Polynomial ℂ) (ν : ℕ) : Polynomial ℂ :=
  X ^ ν * p - n

lemma schur_X_pow_mul {p : Polynomial ℂ} (hp : SchurStable p) (ν : ℕ) :
    SchurStable (X ^ ν * p) := by
  intro z hz
  simp only [eval_mul, eval_pow, eval_X] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · have : z = 0 := (pow_eq_zero hz)
    simp [this]
  · exact hp z hz

/-- Strict boundary small gain implies Schur stability for every positive delay.
The degree condition is properness; the nominal polynomial is not cancelled. -/
theorem closure_schur_of_boundary_lt {p n : Polynomial ℂ}
    (hp : SchurStable p) (hdegree : n.natDegree ≤ p.natDegree)
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → ‖n.eval z‖ < ‖p.eval z‖)
    (ν : ℕ) (hν : 0 < ν) : SchurStable (closurePolynomial p n ν) := by
  have hp0 : p ≠ 0 := C2.GeneralBoundary.boundaryFree_ne_zero
    (C2.GeneralBoundary.boundaryFree_of_schur hp)
  have hbase := schur_X_pow_mul hp ν
  have hbasefree := C2.GeneralBoundary.boundaryFree_of_schur hbase
  have hclose : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(closurePolynomial p n ν).eval z - (X ^ ν * p).eval z‖ <
        ‖(X ^ ν * p).eval z‖ := by
    intro z hz
    simpa [closurePolynomial, norm_mul, norm_pow, hz] using hboundary z hz
  have hqfree := C2.GeneralBoundary.boundaryFree_of_close hbasefree hclose
  apply (C2.GeneralBoundary.schur_iff_insideCount_degree hqfree).mpr
  rw [C2.GeneralBoundary.countInside_eq_of_close hbasefree hclose]
  rw [(C2.GeneralBoundary.schur_iff_insideCount_degree hbasefree).mp hbase]
  symm
  apply natDegree_sub_eq_left_of_natDegree_lt
  rw [natDegree_X_pow_mul ν hp0]
  omega

/-- The zero-delay case is included: strict boundary gain prevents cancellation
of the leading term. Thus the cleared inverse denominator is Schur and has
exactly the same degree as its numerator X^D p, which proves properness. -/
theorem reduced_inverse_polynomial_certificate {p n : Polynomial ℂ}
    (hp : SchurStable p) (hdegree : n.natDegree ≤ p.natDegree)
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → ‖n.eval z‖ < ‖p.eval z‖)
    (D : ℕ) :
    SchurStable (closurePolynomial p n D) ∧
      (closurePolynomial p n D).natDegree = (X ^ D * p).natDegree := by
  have hp0 := C2.GeneralBoundary.boundaryFree_ne_zero
    (C2.GeneralBoundary.boundaryFree_of_schur hp)
  have hbase := schur_X_pow_mul hp D
  have hbasefree := C2.GeneralBoundary.boundaryFree_of_schur hbase
  have hclose : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(closurePolynomial p n D).eval z - (X ^ D * p).eval z‖ <
        ‖(X ^ D * p).eval z‖ := by
    intro z hz
    simpa [closurePolynomial, norm_mul, norm_pow, hz] using hboundary z hz
  have hqfree := C2.GeneralBoundary.boundaryFree_of_close hbasefree hclose
  have hcount : C2.NGamma.RootCountBridge.countInside (closurePolynomial p n D) =
      (X ^ D * p).natDegree := by
    rw [C2.GeneralBoundary.countInside_eq_of_close hbasefree hclose]
    exact (C2.GeneralBoundary.schur_iff_insideCount_degree hbasefree).mp hbase
  have hnbase : n.natDegree ≤ (X ^ D * p).natDegree := by
    rw [natDegree_X_pow_mul D hp0]
    omega
  have hqdeg : (closurePolynomial p n D).natDegree ≤ (X ^ D * p).natDegree := by
    exact (natDegree_sub_le _ _).trans (max_le le_rfl hnbase)
  have hc := C2.NGamma.RootCountBridge.count_partition (closurePolynomial p n D)
    (C2.GeneralBoundary.boundaryFree_roots hqfree)
  have heq : (closurePolynomial p n D).natDegree = (X ^ D * p).natDegree := by omega
  exact ⟨(C2.GeneralBoundary.schur_iff_insideCount_degree hqfree).mpr
    (hcount.trans heq.symm), heq⟩

/-- Transfer-norm form of the reduced rational inverse certificate for D≥0. -/
theorem reduced_inverse_of_transfer_bound {p n : Polynomial ℂ} {μ : ℝ}
    (hp : SchurStable p) (hdegree : n.natDegree ≤ p.natDegree)
    (hμ : μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖n.eval z / p.eval z‖ ≤ μ)
    (D : ℕ) :
    SchurStable (closurePolynomial p n D) ∧
      (closurePolynomial p n D).natDegree = (X ^ D * p).natDegree := by
  apply reduced_inverse_polynomial_certificate hp hdegree _ D
  intro z hz
  have hpz := C2.GeneralBoundary.boundaryFree_of_schur hp z hz
  have hh := lt_of_le_of_lt (hbound z hz) hμ
  rw [norm_div] at hh
  exact (div_lt_one (norm_pos_iff.mpr hpz)).mp hh

/-- H∞ can be supplied as a uniform bound on the unit circle. -/
theorem closure_schur_of_transfer_bound {p n : Polynomial ℂ} {μ : ℝ}
    (hp : SchurStable p) (hdegree : n.natDegree ≤ p.natDegree)
    (hμ : μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖n.eval z / p.eval z‖ ≤ μ)
    (ν : ℕ) (hν : 0 < ν) : SchurStable (closurePolynomial p n ν) := by
  apply closure_schur_of_boundary_lt hp hdegree _ ν hν
  intro z hz
  have hpz := C2.GeneralBoundary.boundaryFree_of_schur hp z hz
  have hh := lt_of_le_of_lt (hbound z hz) hμ
  rw [norm_div] at hh
  exact (div_lt_one (norm_pos_iff.mpr hpz)).mp hh

/-- A finite set of phase bounds covers every chosen phase and positive delay. -/
theorem phase_small_gain {ι : Type*} {p : Polynomial ℂ}
    {n : ι → Polynomial ℂ} {μ : ℝ}
    (hp : SchurStable p) (hdegree : ∀ j, (n j).natDegree ≤ p.natDegree)
    (hμ : μ < 1)
    (hbound : ∀ j z, ‖z‖ = 1 → ‖(n j).eval z / p.eval z‖ ≤ μ)
    (j : ι) (ν : ℕ) (hν : 0 < ν) :
    SchurStable (closurePolynomial p (n j) ν) :=
  closure_schur_of_transfer_bound hp (hdegree j) hμ (hbound j) ν hν

/-- Positive plant-gain scaling preserves the certificate when κ μ < 1.
The polynomial numerator scaling, rather than a claimed model identity, is explicit. -/
theorem closure_schur_gain {p n : Polynomial ℂ} {μ κ : ℝ}
    (hp : SchurStable p) (hdegree : n.natDegree ≤ p.natDegree)
    (hκ : 0 ≤ κ) (hgain : κ * μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖n.eval z / p.eval z‖ ≤ μ)
    (ν : ℕ) (hν : 0 < ν) :
    SchurStable (closurePolynomial p (C (κ : ℂ) * n) ν) := by
  apply closure_schur_of_transfer_bound hp
      ((natDegree_C_mul_le _ _).trans hdegree) hgain _ ν hν
  intro z hz
  calc
    ‖(C (κ : ℂ) * n).eval z / p.eval z‖ = κ * ‖n.eval z / p.eval z‖ := by
      simp [mul_div_assoc, norm_mul, Complex.norm_real, abs_of_nonneg hκ]
    _ ≤ κ * μ := mul_le_mul_of_nonneg_left (hbound z hz) hκ

/-- The manuscript's reciprocal gain interval, with μ>0 made explicit. -/
theorem gain_condition_of_interval {κ μ : ℝ} (hμ : 0 < μ) (hκ : κ < 1 / μ) :
    κ * μ < 1 := (lt_div_iff₀ hμ).mp hκ

section BanachSmallGain
variable {R : Type*} [NormedRing R] [NormOneClass R] [HasSummableGeomSeries R]

/-- Neumann inverse, both inverse identities, and its quantitative bound. -/
theorem neumann_inverse {h delay : R} (hh : ‖h‖ < 1) (hd : ‖delay‖ ≤ 1) :
    let u := ∑' k : ℕ, (h * delay) ^ k
    (1 - h * delay) * u = 1 ∧ u * (1 - h * delay) = 1 ∧
      ‖u‖ ≤ (1 - ‖h * delay‖)⁻¹ := by
  have hhd : ‖h * delay‖ < 1 := lt_of_le_of_lt
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg h) hd)) hh
  exact ⟨mul_neg_geom_series _ hhd, geom_series_mul_neg _ hhd,
    by simpa using tsum_geometric_le_of_norm_lt_one (h * delay) hhd⟩

/-- Reduced-loop factorization and stable invertibility in a normed commutative
ring with convergent Neumann series. Interpreting R as a stable transfer algebra
is explicit; this theorem does not claim that a state realization is stable. -/
theorem reduced_loop_unit {R : Type*} [NormedCommRing R]
    [HasSummableGeomSeries R] {f shift delay : R}
    (a : Rˣ) (ha : (a : R) = 1 + f * shift)
    (hh : ‖f * (↑a⁻¹ : R)‖ < 1) (hd : ‖delay‖ ≤ 1) :
    IsUnit (1 + f * shift - f * delay) := by
  have hsmall : ‖(f * (↑a⁻¹ : R)) * delay‖ < 1 := lt_of_le_of_lt
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hd)) hh
  have hu := isUnit_one_sub_of_norm_lt_one hsmall
  have hfactor : 1 + f * shift - f * delay =
      (a : R) * (1 - (f * (↑a⁻¹ : R)) * delay) := by
    rw [mul_sub, mul_one]
    have hi : (a : R) * (f * (↑a⁻¹ : R)) = f := by
      calc
        (a : R) * (f * (↑a⁻¹ : R)) = f * ((a : R) * (↑a⁻¹ : R)) := by ring
        _ = f := by simp
    rw [← mul_assoc, hi, ha]
  rw [hfactor]
  exact a.isUnit.mul hu

end BanachSmallGain

section MatrixBridge
open Matrix
open scoped NNReal ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual matrix spectrum equals the zeros of the uncancelled charpoly. -/
theorem mem_spectrum_iff_charpoly_eval (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ A.charpoly.eval z = 0 := by
  rw [charpoly_eval]
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Explicit row-sum norm, independent of local matrix norm instances. -/
def matrixRowNorm (A : Matrix ι ι ℂ) : ℝ :=
  ↑(Finset.univ.sup fun i => ∑ j, ‖A i j‖₊)

/-- Schur roots imply strict spectral-radius stability of the actual matrix. -/
theorem spectralRadius_lt_one_of_charpoly_schur (A : Matrix ι ι ℂ)
    (h : SchurStable A.charpoly) : spectralRadius ℂ A < 1 := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    letI := hi
    simp [spectralRadius, spectrum.mem_iff]
  | inr hi =>
    letI := hi
    letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    apply spectrum.spectralRadius_lt_of_forall_lt A
    intro z hz
    exact_mod_cast h z ((mem_spectrum_iff_charpoly_eval A z).mp hz)

/-- Schur stability gives an all-time exponential bound on actual matrix powers. -/
theorem matrix_exponential_of_charpoly_schur (A : Matrix ι ι ℂ)
    (h : SchurStable A.charpoly) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ n : ℕ, matrixRowNorm (A ^ n) ≤ C * q ^ n := by
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨C, q, hC, hq, hq1, hb⟩ := exponential_powers_of_spectralRadius_lt_one A
    (spectralRadius_lt_one_of_charpoly_schur A h)
  exact ⟨C, q, hC, hq, hq1, fun n => by
    simpa only [matrixRowNorm, Matrix.linfty_opNorm_def] using hb n⟩

/-- A row-sum bound controls every state component for arbitrary initial states. -/
theorem mulVec_component_le_rowNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) (i : ι) :
    ‖(A *ᵥ x) i‖ ≤ matrixRowNorm A * ‖x‖ := by
  have hrow : (∑ j, ‖A i j‖) ≤ matrixRowNorm A := by
    unfold matrixRowNorm
    have hh := (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
    simpa only [NNReal.coe_sum, coe_nnnorm] using (show ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤
        ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : NNReal) : ℝ) from hh)
  calc
    ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖A i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixRowNorm A * ‖x‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg _)

/-- Internal exponential decay of every state follows from the polynomial
certificate, without controllability or observability hypotheses. -/
theorem state_exponential_of_charpoly_schur (A : Matrix ι ι ℂ)
    (h : SchurStable A.charpoly) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ (x : ι → ℂ) (n : ℕ) (i : ι), ‖((A ^ n) *ᵥ x) i‖ ≤ C * q ^ n * ‖x‖ := by
  obtain ⟨C, q, hC, hq, hq1, hb⟩ := matrix_exponential_of_charpoly_schur A h
  exact ⟨C, q, hC, hq, hq1, fun x n i =>
    (mulVec_component_le_rowNorm _ x i).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))⟩

/-- An actual eigenvector evolves by scalar powers, without diagonalizability. -/
theorem matrix_power_mulVec_eigen (A : Matrix ι ι ℂ) (x : ι → ℂ) (z : ℂ)
    (hx : A *ᵥ x = z • x) (n : ℕ) : (A ^ n) *ᵥ x = z ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx,
      smul_smul, pow_succ]

/-- The converse direction of the internal exponential stability criterion. -/
theorem charpoly_schur_of_state_exponential (A : Matrix ι ι ℂ)
    {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ (x : ι → ℂ) (n : ℕ) (i : ι),
      ‖((A ^ n) *ᵥ x) i‖ ≤ C * q ^ n * ‖x‖) : SchurStable A.charpoly := by
  intro z hz
  rw [charpoly_eval] at hz
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hev : A *ᵥ x = z • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
    exact (sub_eq_zero.mp he).symm
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hx (funext hh)
  have ht : Filter.Tendsto (fun n : ℕ => ((A ^ n) *ᵥ x) i) Filter.atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hb x n i)
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
    simpa using hp.mul_const ‖x‖
  have hp : Filter.Tendsto (fun n : ℕ => z ^ n) Filter.atTop (𝓝 0) := by
    have hh := ht.div_const (x i)
    simpa only [matrix_power_mulVec_eigen A x z hev, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ hi, zero_div] using hh
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp

/-- Exact spectral/dynamical equivalence for a finite exposed or retained matrix. -/
theorem charpoly_schur_iff_state_exponential (A : Matrix ι ι ℂ) :
    SchurStable A.charpoly ↔
      ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
        ∀ (x : ι → ℂ) (n : ℕ) (i : ι),
          ‖((A ^ n) *ᵥ x) i‖ ≤ C * q ^ n * ‖x‖ := by
  constructor
  · exact state_exponential_of_charpoly_schur A
  · rintro ⟨C, q, _, hq, hq1, hb⟩
    exact charpoly_schur_of_state_exponential A hq.le hq1 hb

/-- Direct application to the explicit retained delay-line realization.
Properness follows from the proved numerator degree theorem. -/
theorem retainedClosure_schur_of_small_gain (A : Matrix ι ι ℂ)
    (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (ν : ℕ) : SchurStable (retainedClosure A B C D ν).charpoly := by
  rw [retainedClosure_charpoly]
  exact closure_schur_of_transfer_bound hp (phaseNumerator_natDegree_le A B C D)
    hμ hbound (ν + 1) (by omega)

end MatrixBridge

end Article15
end
end CombinedSource8

/-! Source module Article15.Lifting -/
section CombinedSource9

/-! Exact held-input lifting and causal block substitution for Article 15.
The algebraic results allow arbitrary finite state and input dimensions.
The analytic bridge proves original-fast-time exponential stability in both
directions. Neither the monodromy formula nor stability is assumed. -/
noncomputable section
namespace Article15
open Matrix Finset
open scoped BigOperators NNReal ENNReal

section HeldInput
variable {R n p : Type*} [CommRing R] [Fintype n] [Fintype p] [DecidableEq n]

/-- Fast dynamics with the same held input throughout a frame. -/
def heldEvolution (A : Matrix n n R) (B : Matrix n p R)
    (u : p → R) (x : n → R) : ℕ → (n → R)
  | 0 => x
  | k + 1 => A *ᵥ heldEvolution A B u x k + B *ᵥ u

/-- Exact finite-horizon lift, including arbitrary initial state. -/
theorem heldEvolution_formula (A : Matrix n n R) (B : Matrix n p R)
    (u : p → R) (x : n → R) (m : ℕ) :
    heldEvolution A B u x m =
      (A ^ m) *ᵥ x + ∑ i ∈ range m, (A ^ i) *ᵥ (B *ᵥ u) := by
  induction m with
  | zero => simp [heldEvolution]
  | succ m ih =>
    rw [heldEvolution, ih, Matrix.mulVec_add, Finset.sum_range_succ']
    have hsum : A *ᵥ (∑ i ∈ range m, (A ^ i) *ᵥ (B *ᵥ u)) =
        ∑ i ∈ range m, A *ᵥ ((A ^ i) *ᵥ (B *ᵥ u)) := by
      exact map_sum A.mulVecLin _ _
    rw [hsum]
    simp only [pow_zero, Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    abel
/-- The manuscript's summed input matrix. -/
def liftedInputMatrix (A : Matrix n n R) (B : Matrix n p R) (m : ℕ) : Matrix n p R :=
  ∑ j ∈ range m, A ^ j * B

/-- Matrix-coefficient form of the exact held-input lift. -/
theorem heldEvolution_matrix_formula (A : Matrix n n R) (B : Matrix n p R)
    (u : p → R) (x : n → R) (m : ℕ) :
    heldEvolution A B u x m = (A ^ m) *ᵥ x + liftedInputMatrix A B m *ᵥ u := by
  rw [heldEvolution_formula]
  congr 1
  symm
  simp only [liftedInputMatrix, Matrix.mulVec_mulVec]
  exact map_sum (Matrix.mulVec.addMonoidHomLeft u) _ _

end HeldInput

section CausalClosure
variable {R g i p : Type*} [CommRing R]
variable [Fintype g] [Fintype i] [Fintype p]

/-- Monodromy blocks obtained by the stated sample-compute-hold schedule.
`alpha` may be a matrix; the manuscript's SISO inverse is a special case. -/
def closedMonodromy
    (Ag : Matrix g g R) (Bg : Matrix g p R)
    (AI : Matrix i i R) (BI : Matrix i p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R)
    (Cu Cs : Matrix p i R) : Matrix (g ⊕ i) (g ⊕ i) R :=
  Matrix.fromBlocks
    (Ag + Bg * Du * alpha * Cg) (Bg * Cu - Bg * Du * alpha * Cs)
    (BI * alpha * Cg) (AI - BI * alpha * Cs)

/-- Substitution proves the complete zero-reference block state update.
Both state components are arbitrary; no zero-state transfer cancellation is used. -/
theorem closedMonodromy_mulVec
    (Ag : Matrix g g R) (Bg : Matrix g p R)
    (AI : Matrix i i R) (BI : Matrix i p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R)
    (Cu Cs : Matrix p i R) (xg : g → R) (xi : i → R) :
    closedMonodromy Ag Bg AI BI Du alpha Cg Cu Cs *ᵥ Sum.elim xg xi =
      Sum.elim
        (Ag *ᵥ xg + Bg *ᵥ (Cu *ᵥ xi + Du *ᵥ (alpha *ᵥ (Cg *ᵥ xg - Cs *ᵥ xi))))
        (AI *ᵥ xi + BI *ᵥ (alpha *ᵥ (Cg *ᵥ xg - Cs *ᵥ xi))) := by
  rw [closedMonodromy, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub]
  ext k
  cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply] <;> abel

/-- The reference-input column is the same for both scheduled state updates. -/
theorem reference_column_mulVec
    (Bg : Matrix g p R) (BI : Matrix i p R)
    (Du alpha : Matrix p p R) (r : p → R) :
    (Matrix.fromRows (Bg * Du * alpha) (BI * alpha)) *ᵥ r =
      Sum.elim (Bg *ᵥ (Du *ᵥ (alpha *ᵥ r))) (BI *ᵥ (alpha *ᵥ r)) := by
  rw [Matrix.fromRows_mulVec]
  simp only [← Matrix.mulVec_mulVec]
/-- The full affine update includes the reference column Gamma, with exactly
 the same causal substitution used to derive Phi. -/
theorem closedMonodromy_reference_update
    (Ag : Matrix g g R) (Bg : Matrix g p R)
    (AI : Matrix i i R) (BI : Matrix i p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R)
    (Cu Cs : Matrix p i R) (xg : g → R) (xi : i → R) (r : p → R) :
    closedMonodromy Ag Bg AI BI Du alpha Cg Cu Cs *ᵥ Sum.elim xg xi +
      (Matrix.fromRows (Bg * Du * alpha) (BI * alpha)) *ᵥ r =
      Sum.elim
        (Ag *ᵥ xg + Bg *ᵥ (Cu *ᵥ xi + Du *ᵥ (alpha *ᵥ (r + Cg *ᵥ xg - Cs *ᵥ xi))))
        (AI *ᵥ xi + BI *ᵥ (alpha *ᵥ (r + Cg *ᵥ xg - Cs *ᵥ xi))) := by
  rw [closedMonodromy_mulVec, reference_column_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  ext k
  cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply] <;> abel

end CausalClosure

section PhaseOutput
variable {R n p o : Type*} [CommRing R]
variable [Fintype n] [Fintype p] [DecidableEq n]

/-- Exact output at a phase of the held-input fast evolution. Strict properness
is represented by output Cp*x, with no instantaneous input term. -/
theorem held_phase_output (Cp : Matrix o n R) (A : Matrix n n R) (B : Matrix n p R)
    (u : p → R) (x : n → R) (j : ℕ) :
    Cp *ᵥ heldEvolution A B u x j =
      (Cp * A ^ j) *ᵥ x + (Cp * liftedInputMatrix A B j) *ᵥ u := by
  rw [heldEvolution_matrix_formula, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec]

/-- The claimed phase matrices C_j and D_j follow from substituting the held
control into the output; no transfer-function cancellation is used. -/
theorem phase_output_matrices (C0 : Matrix o n R) (β : Matrix o p R)
    (Kx : Matrix p n R) (Kw : Matrix p p R) (x : n → R) (w : p → R) :
    (C0 + β * Kx) *ᵥ x + (β * Kw) *ᵥ w =
      C0 *ᵥ x + β *ᵥ (Kx *ᵥ x + Kw *ᵥ w) := by
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel
end PhaseOutput

section IntersampleConstruction
variable {R g i p : Type*} [CommRing R]
variable [Fintype g] [Fintype i] [Fintype p] [DecidableEq g] [DecidableEq i]

/-- Explicit within-frame reconstruction from the same held control law.
The slow state is held between updates; its next update belongs to the next frame. -/
def causalIntersample (Ag : Matrix g g R) (Bg : Matrix g p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R) (Cu Cs : Matrix p i R)
    (j : ℕ) : Matrix (g ⊕ i) (g ⊕ i) R :=
  let Bj := liftedInputMatrix Ag Bg j
  Matrix.fromBlocks (Ag ^ j + Bj * Du * alpha * Cg)
    (Bj * Cu - Bj * Du * alpha * Cs) 0 1

/-- The reconstruction is derived from the independently defined fast recursion. -/
theorem causalIntersample_mulVec (Ag : Matrix g g R) (Bg : Matrix g p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R) (Cu Cs : Matrix p i R)
    (xg : g → R) (xi : i → R) (j : ℕ) :
    causalIntersample Ag Bg Du alpha Cg Cu Cs j *ᵥ Sum.elim xg xi =
      Sum.elim (heldEvolution Ag Bg
        (Cu *ᵥ xi + Du *ᵥ (alpha *ᵥ (Cg *ᵥ xg - Cs *ᵥ xi))) xg j) xi := by
  rw [causalIntersample, Matrix.fromBlocks_mulVec, heldEvolution_matrix_formula]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
  ext k
  cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply] <;> abel

/-- The phase-zero reconstruction recovers the complete state. -/
theorem causalIntersample_zero (Ag : Matrix g g R) (Bg : Matrix g p R)
    (Du alpha : Matrix p p R) (Cg : Matrix p g R) (Cu Cs : Matrix p i R) :
    causalIntersample Ag Bg Du alpha Cg Cu Cs 0 = 1 := by
  simp [causalIntersample, liftedInputMatrix]
/-- The one-frame matrix is computed from the fast dynamics and control law. -/
def scheduledMonodromy (Ag : Matrix g g R) (Bg : Matrix g p R)
    (AI : Matrix i i R) (BI : Matrix i p R) (Du alpha : Matrix p p R)
    (Cg : Matrix p g R) (Cu Cs : Matrix p i R) (m : ℕ) :
    Matrix (g ⊕ i) (g ⊕ i) R :=
  closedMonodromy (Ag ^ m) (liftedInputMatrix Ag Bg m) AI BI Du alpha Cg Cu Cs

/-- Independent fast recursion and the slow controller update give precisely
 the scheduled monodromy, for every initial state. -/
theorem scheduledMonodromy_step (Ag : Matrix g g R) (Bg : Matrix g p R)
    (AI : Matrix i i R) (BI : Matrix i p R) (Du alpha : Matrix p p R)
    (Cg : Matrix p g R) (Cu Cs : Matrix p i R) (m : ℕ)
    (xg : g → R) (xi : i → R) :
    scheduledMonodromy Ag Bg AI BI Du alpha Cg Cu Cs m *ᵥ Sum.elim xg xi =
      Sum.elim (heldEvolution Ag Bg
        (Cu *ᵥ xi + Du *ᵥ (alpha *ᵥ (Cg *ᵥ xg - Cs *ᵥ xi))) xg m)
        (AI *ᵥ xi + BI *ᵥ (alpha *ᵥ (Cg *ᵥ xg - Cs *ᵥ xi))) := by
  rw [scheduledMonodromy, closedMonodromy_mulVec, heldEvolution_matrix_formula]

end IntersampleConstruction

/-- The scalar causal algebraic loop has the stated solution when its denominator
is nonzero. This proves the substitution used before the block assembly. -/
theorem scalar_correction_solution {K : Type*} [Field K]
    (Ds r yfast ymodel Cstate : K) (h : 1 + Ds ≠ 0) :
    let r₂ := (1 + Ds)⁻¹ * (r + yfast - ymodel - Cstate)
    r₂ = r + yfast - ymodel - (Cstate + Ds * r₂) := by
  dsimp
  field_simp [h]
  <;> ring


section PeriodicDecay
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform row-sum estimates also control the full state norm. -/
theorem mulVec_norm_le_rowNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖A *ᵥ x‖ ≤ matrixRowNorm A * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg ?_).mpr
  · exact mulVec_component_le_rowNorm A x
  · exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)

/-- Exact finite-frame reconstruction of an autonomous sampled realization.
The maps R encode the scheduled intersample state evolution. -/
def reconstructedTrajectory {m : ℕ} (hm : 0 < m)
    (R : Fin m → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (x : ι → ℂ) (k : ℕ) : ι → ℂ :=
  R ⟨k % m, Nat.mod_lt k hm⟩ *ᵥ ((A ^ (k / m)) *ᵥ x)

/-- Original fast-time exponential decay, with a genuine rate theta^k,
follows from Schur stability and finite intersample reconstruction maps. -/
theorem reconstructedTrajectory_exponential {m : ℕ} (hm : 0 < m)
    (R : Fin m → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (hA : SchurStable A.charpoly) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : ι → ℂ) (k : ℕ),
        ‖reconstructedTrajectory hm R A x k‖ ≤ K * θ ^ k * ‖x‖ := by
  classical
  obtain ⟨C, q, hC, hq, hq1, hb⟩ := matrix_exponential_of_charpoly_schur A hA
  let θ : ℝ := q ^ (1 / (m : ℝ))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hθ : 0 < θ := Real.rpow_pos_of_pos hq _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq.le hq1 (by positivity)
  have hθm : θ ^ m = q := by
    dsimp [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have hmul : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  let L : ℝ := 1 + ∑ j : Fin m, matrixRowNorm (R j)
  have hRnonneg : ∀ j, 0 ≤ matrixRowNorm (R j) := fun _ => NNReal.coe_nonneg _
  have hL : 0 < L := by
    dsimp [L]
    have hsum := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hRnonneg j)
    linarith
  have hRL : ∀ j, matrixRowNorm (R j) ≤ L := by
    intro j
    have hj := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hRnonneg i)
      (Finset.mem_univ j)
    dsimp [L]
    linarith
  refine ⟨L * C / θ ^ m, θ, div_pos (mul_pos hL hC) (pow_pos hθ _), hθ, hθ1, ?_⟩
  intro x k
  let j : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  let ℓ := k / m
  have hbound : ‖(A ^ ℓ) *ᵥ x‖ ≤ C * q ^ ℓ * ‖x‖ :=
    (mulVec_norm_le_rowNorm _ x).trans
      (mul_le_mul_of_nonneg_right (hb ℓ) (norm_nonneg x))
  have hphase : θ ^ m ≤ θ ^ j.val :=
    pow_le_pow_of_le_one hθ.le hθ1.le (Nat.le_of_lt j.isLt)
  have hscale : θ ^ (ℓ*m) ≤ θ ^ (ℓ*m+j.val) / θ ^ m := by
    apply (le_div_iff₀ (pow_pos hθ _)).mpr
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hphase (pow_nonneg hθ.le _)
  have hindex : ℓ*m+j.val = k := by
    dsimp [ℓ, j]
    simpa [Nat.mul_comm] using Nat.div_add_mod k m
  have hpow : q ^ ℓ = θ ^ (ℓ*m) := by rw [← hθm, ← pow_mul, Nat.mul_comm]
  calc
    ‖reconstructedTrajectory hm R A x k‖ = ‖R j *ᵥ ((A ^ ℓ) *ᵥ x)‖ := rfl
    _ ≤ matrixRowNorm (R j) * ‖(A ^ ℓ) *ᵥ x‖ := mulVec_norm_le_rowNorm _ _
    _ ≤ L * (C * q ^ ℓ * ‖x‖) :=
      mul_le_mul (hRL j) hbound (norm_nonneg _) hL.le
    _ = L * C * θ ^ (ℓ*m) * ‖x‖ := by rw [hpow]; ring
    _ ≤ L * C * (θ ^ (ℓ*m+j.val) / θ ^ m) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (mul_nonneg hL.le hC.le))
        (norm_nonneg _)
    _ = (L * C / θ ^ m) * θ ^ k * ‖x‖ := by rw [hindex]; ring

/-- Sampling a reconstruction whose phase-zero map is identity exactly recovers
all powers of the monodromy, not merely its input-output behavior. -/
theorem reconstructedTrajectory_at_sample {m : ℕ} (hm : 0 < m)
    (R : Fin m → Matrix ι ι ℂ) (hR : R ⟨0, hm⟩ = 1)
    (A : Matrix ι ι ℂ) (x : ι → ℂ) (ℓ : ℕ) :
    reconstructedTrajectory hm R A x (ℓ*m) = (A ^ ℓ) *ᵥ x := by
  simp [reconstructedTrajectory, Nat.mul_div_left _ hm, hR]
/-- Finite-period lifting preserves internal exponential stability in both
 directions, using actual fast-time k and arbitrary initial states. -/
theorem reconstructedTrajectory_exponential_iff {m : ℕ} (hm : 0 < m)
    (R : Fin m → Matrix ι ι ℂ) (hR : R ⟨0, hm⟩ = 1) (A : Matrix ι ι ℂ) :
    SchurStable A.charpoly ↔
      ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
        ∀ (x : ι → ℂ) (k : ℕ),
          ‖reconstructedTrajectory hm R A x k‖ ≤ K * θ ^ k * ‖x‖ := by
  constructor
  · exact reconstructedTrajectory_exponential hm R A
  · rintro ⟨K, θ, hK, hθ, hθ1, hb⟩
    apply charpoly_schur_of_state_exponential A (pow_nonneg hθ.le m)
      (pow_lt_one₀ hθ.le hθ1 (Nat.ne_of_gt hm))
    intro x ℓ i
    have hsample := hb x (ℓ*m)
    rw [reconstructedTrajectory_at_sample hm R hR] at hsample
    have hsample' : ‖(A ^ ℓ) *ᵥ x‖ ≤ K * (θ ^ m) ^ ℓ * ‖x‖ := by
      simpa only [← pow_mul, Nat.mul_comm] using hsample
    exact (norm_le_pi_norm _ i).trans hsample'

/-- For the complete finite matrix, Schur roots and spectral radius below one
are exactly equivalent. -/
theorem spectralRadius_lt_one_iff_schur (A : Matrix ι ι ℂ) :
    spectralRadius ℂ A < 1 ↔ SchurStable A.charpoly := by
  constructor
  · intro h z hz
    have hzspec := (mem_spectrum_iff_charpoly_eval A z).mpr hz
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
      unfold spectralRadius
      exact le_iSup_of_le z (le_iSup_of_le hzspec (le_refl _))
    exact_mod_cast hle.trans_lt h
  · exact spectralRadius_lt_one_of_charpoly_schur A

/-- Multiplying an uncancelled characteristic polynomial by a power of X adds
only zero spectral values, and therefore preserves the exact spectral radius. -/
theorem spectralRadius_eq_of_charpoly_factor
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (k : ℕ)
    (hchar : A.charpoly = Polynomial.X ^ k * B.charpoly) :
    spectralRadius ℂ A = spectralRadius ℂ B := by
  apply le_antisymm
  · unfold spectralRadius
    refine iSup_le fun z => iSup_le fun hz => ?_
    by_cases hz0 : z = 0
    · subst z
      simp
    · have hroot := (mem_spectrum_iff_charpoly_eval A z).mp hz
      rw [hchar] at hroot
      have hrootB : B.charpoly.eval z = 0 := by
        simpa [hz0] using hroot
      have hspecB := (mem_spectrum_iff_charpoly_eval B z).mpr hrootB
      exact le_iSup_of_le z (le_iSup_of_le hspecB (le_refl _))
  · unfold spectralRadius
    refine iSup_le fun z => iSup_le fun hz => ?_
    have hrootB := (mem_spectrum_iff_charpoly_eval B z).mp hz
    have hrootA : A.charpoly.eval z = 0 := by rw [hchar]; simp [hrootB]
    have hspecA := (mem_spectrum_iff_charpoly_eval A z).mpr hrootA
    exact le_iSup_of_le z (le_iSup_of_le hspecA (le_refl _))

/-- The nilpotent augmentation preserves radius even in zero-dimensional
retained systems and for nonzero redundant initial states. -/
theorem redundantExtension_radius_preserved {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (N : Matrix κ κ ℂ)
    (hN : IsNilpotent N) :
    spectralRadius ℂ (redundantExtension A C N) = spectralRadius ℂ A :=
  spectralRadius_eq_of_charpoly_factor _ _ _ (redundantExtension_charpoly A C N hN)

end PeriodicDecay

section ScheduledStability
variable {g i p : Type*} [Fintype g] [Fintype i] [Fintype p]
variable [DecidableEq g] [DecidableEq i]

/-- Theorem 3.1's internal stability equivalence for the explicit causal
 sample-compute-hold realization, with all fast and slow initial states. -/
theorem scheduled_internal_exponential_iff
    (Ag : Matrix g g ℂ) (Bg : Matrix g p ℂ) (AI : Matrix i i ℂ) (BI : Matrix i p ℂ)
    (Du alpha : Matrix p p ℂ) (Cg : Matrix p g ℂ) (Cu Cs : Matrix p i ℂ)
    (m : ℕ) (hm : 0 < m) :
    SchurStable (scheduledMonodromy Ag Bg AI BI Du alpha Cg Cu Cs m).charpoly ↔
      ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
        ∀ (x : g ⊕ i → ℂ) (k : ℕ),
          ‖reconstructedTrajectory hm
            (fun j => causalIntersample Ag Bg Du alpha Cg Cu Cs j.val)
            (scheduledMonodromy Ag Bg AI BI Du alpha Cg Cu Cs m) x k‖
            ≤ K * θ ^ k * ‖x‖ := by
  apply reconstructedTrajectory_exponential_iff hm
  exact causalIntersample_zero Ag Bg Du alpha Cg Cu Cs
/-- Spectral-radius form of the exact fixed-delay internal-stability test. -/
theorem scheduled_spectralRadius_exponential_iff
    (Ag : Matrix g g ℂ) (Bg : Matrix g p ℂ) (AI : Matrix i i ℂ) (BI : Matrix i p ℂ)
    (Du alpha : Matrix p p ℂ) (Cg : Matrix p g ℂ) (Cu Cs : Matrix p i ℂ)
    (m : ℕ) (hm : 0 < m) :
    spectralRadius ℂ (scheduledMonodromy Ag Bg AI BI Du alpha Cg Cu Cs m) < 1 ↔
      ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
        ∀ (x : g ⊕ i → ℂ) (k : ℕ),
          ‖reconstructedTrajectory hm
            (fun j => causalIntersample Ag Bg Du alpha Cg Cu Cs j.val)
            (scheduledMonodromy Ag Bg AI BI Du alpha Cg Cu Cs m) x k‖
            ≤ K * θ ^ k * ‖x‖ := by
  rw [spectralRadius_lt_one_iff_schur]
  exact scheduled_internal_exponential_iff Ag Bg AI BI Du alpha Cg Cu Cs m hm

end ScheduledStability
end Article15
end
end CombinedSource9

/-! Source module Article15.DelayResidues -/
section CombinedSource10

/-! Concrete fast-age register decomposition at a slow-frame boundary.
Age index `i=0` denotes age one. The retained ages are `r+m*k` for
`0 ≤ k ≤ ν`, so the physical delay is `d=r+m*ν+1` and the selected phase
is `m-1-r`. All other ages form a strictly lower triangular, nilpotent block.
-/
noncomputable section
namespace Article15
open Matrix Polynomial Set
open scoped BigOperators

def activeAge (m r ν : ℕ) (k : Fin (ν + 1)) : Fin (r + m * ν + 1) :=
  ⟨r + m * k.val, by have hk : k.val ≤ ν := Nat.le_of_lt_succ k.isLt; nlinarith⟩

theorem activeAge_injective {m r ν : ℕ} (hm : 0 < m) :
    Function.Injective (activeAge m r ν) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [activeAge] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

abbrev UnusedAge (m r ν : ℕ) :=
  {i : Fin (r + m * ν + 1) // i ∉ Set.range (activeAge m r ν)}

noncomputable instance unusedAgeFintype (m r ν : ℕ) : Fintype (UnusedAge m r ν) :=
  by unfold UnusedAge; exact Fintype.ofFinite _

def ageCoordinate {n : Type*} (m r ν : ℕ) :
    ((n ⊕ Fin (ν + 1)) ⊕ UnusedAge m r ν) → (n ⊕ Fin (r + m * ν + 1))
  | Sum.inl (Sum.inl i) => Sum.inl i
  | Sum.inl (Sum.inr k) => Sum.inr (activeAge m r ν k)
  | Sum.inr i => Sum.inr i.val

theorem ageCoordinate_bijective {n : Type*} {m r ν : ℕ} (hm : 0 < m) :
    Function.Bijective (ageCoordinate (n := n) m r ν) := by
  classical
  constructor
  · intro i j hij
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [ageCoordinate, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl] at hij
    · exact congrArg (fun k => Sum.inl (Sum.inl k)) hij
    · exact congrArg (fun k => Sum.inl (Sum.inr k)) (activeAge_injective hm hij)
    · exact False.elim (j.property ⟨i, hij⟩)
    · exact False.elim (i.property ⟨j, hij.symm⟩)
    · exact congrArg Sum.inr (Subtype.ext hij)
  · intro i
    cases i with
    | inl i => exact ⟨Sum.inl (Sum.inl i), rfl⟩
    | inr i =>
      by_cases hi : i ∈ Set.range (activeAge m r ν)
      · rcases hi with ⟨k, rfl⟩
        exact ⟨Sum.inl (Sum.inr k), rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩

def agePermutation (n : Type*) (m r ν : ℕ) (hm : 0 < m) :
    ((n ⊕ Fin (ν + 1)) ⊕ UnusedAge m r ν) ≃ (n ⊕ Fin (r + m * ν + 1)) :=
  Equiv.ofBijective (ageCoordinate m r ν) (ageCoordinate_bijective hm)

/-- Concrete complete slow-frame register: fresh ages are the reversed phase
outputs, and every older age is shifted by exactly `m` fast samples. -/
def slowRegisterMatrix {n : Type*} (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ) (m d : ℕ) :
    Matrix (n ⊕ Fin d) (n ⊕ Fin d) ℂ :=
  Matrix.fromBlocks A
    (fun i j => if j.val + 1 = d then B i () else 0)
    (fun i j => if i.val < m then C (m - 1 - i.val) () j else 0)
    (fun i j => (if i.val < m ∧ j.val + 1 = d then D (m - 1 - i.val) () () else 0) +
      if i.val = j.val + m then 1 else 0)

theorem activeAge_last_iff {m r ν : ℕ} (hm : 0 < m) (k : Fin (ν + 1)) :
    (activeAge m r ν k).val + 1 = r + m * ν + 1 ↔ k = Fin.last ν := by
  constructor
  · intro h
    apply Fin.ext
    change k.val = ν
    apply Nat.eq_of_mul_eq_mul_left hm
    dsimp [activeAge] at h
    omega
  · rintro rfl
    simp [activeAge]

theorem activeAge_val_last_iff {m r ν : ℕ} (hm : 0 < m) (k : Fin (ν + 1)) :
    (activeAge m r ν k).val = r + m * ν ↔ k = Fin.last ν := by
  simpa only [Nat.add_left_inj] using activeAge_last_iff hm k

@[simp] theorem activeAge_zero_val (m r ν : ℕ) :
    (activeAge m r ν 0).val = r := by simp [activeAge]

theorem activeAge_fresh_iff {m r ν : ℕ} (hr : r < m) (k : Fin (ν + 1)) :
    (activeAge m r ν k).val < m ↔ k = 0 := by
  constructor
  · intro h
    apply Fin.ext
    change k.val = 0
    dsimp [activeAge] at h
    by_contra hk
    have hk1 : 1 ≤ k.val := by omega
    nlinarith
  · rintro rfl
    simpa [activeAge] using hr

theorem activeAge_shift_iff {m r ν : ℕ} (hm : 0 < m) (i j : Fin (ν + 1)) :
    (activeAge m r ν i).val = (activeAge m r ν j).val + m ↔ i.val = j.val + 1 := by
  dsimp [activeAge]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      m * i.val = m * j.val + m := by omega
      _ = m * (j.val + 1) := by ring
  · intro h
    rw [h]
    ring

theorem unusedAge_not_last {m r ν : ℕ} (i : UnusedAge m r ν) :
    i.val.val + 1 ≠ r + m * ν + 1 := by
  intro h
  apply i.property
  refine ⟨Fin.last ν, ?_⟩
  apply Fin.ext
  dsimp [activeAge]
  omega

theorem unusedAge_val_not_last {m r ν : ℕ} (i : UnusedAge m r ν) :
    i.val.val ≠ r + m * ν := by
  intro h
  apply unusedAge_not_last i
  omega

theorem activeAge_not_from_unused {m r ν : ℕ} (hr : r < m)
    (k : Fin (ν + 1)) (i : UnusedAge m r ν) :
    (activeAge m r ν k).val ≠ i.val.val + m := by
  refine Fin.cases ?_ (fun j => ?_) k
  · intro h
    dsimp [activeAge] at h
    omega
  · intro h
    apply i.property
    refine ⟨j.castSucc, ?_⟩
    apply Fin.ext
    dsimp [activeAge] at h ⊢
    nlinarith

/-- The unused block is the genuine m-step shift on the unselected ages. -/
def unusedAgeShift (m r ν : ℕ) : Matrix (UnusedAge m r ν) (UnusedAge m r ν) ℂ :=
  fun i j => if i.val.val = j.val.val + m then 1 else 0

section Decomposition
variable {n : Type*} [Fintype n] [DecidableEq n]

def unusedDrive (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ) (m r ν : ℕ) :
    Matrix (UnusedAge m r ν) (n ⊕ Fin (ν + 1)) ℂ :=
  fun i j => slowRegisterMatrix A B C D m (r + m * ν + 1)
    (Sum.inr i.val) (ageCoordinate m r ν (Sum.inl j))

omit [Fintype n] [DecidableEq n] in
/-- The explicit age permutation isolates the retained phase closure; the upper
right block is proved zero directly from the concrete register entries. -/
theorem slowRegister_permuted (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m r ν : ℕ) (hm : 0 < m) (hr : r < m) :
    (slowRegisterMatrix A B C D m (r + m * ν + 1)).submatrix
      (agePermutation n m r ν hm) (agePermutation n m r ν hm) =
      redundantExtension (retainedClosure A B (C (m - 1 - r)) (D (m - 1 - r)) ν)
        (unusedDrive A B C D m r ν) (unusedAgeShift m r ν) := by
  classical
  ext ((i | i) | i) ((j | j) | j)
  · rfl
  · simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
      retainedClosure, delayOutput, Matrix.mul_apply, Pi.single_apply, activeAge_val_last_iff hm]
  · simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
      unusedAge_val_not_last]
  · by_cases hi : i = 0
    · subst i
      simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
        retainedClosure, delayInput, Matrix.mul_apply, Pi.single_apply, activeAge, hr]
    · simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
        retainedClosure, delayInput, Matrix.mul_apply, Pi.single_apply,
        activeAge_fresh_iff hr, hi]
  · by_cases hi : i = 0 <;> by_cases hj : j = Fin.last ν
    all_goals simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
      retainedClosure, delayInput, delayOutput, delayShift, Matrix.mul_apply, Pi.single_apply,
      activeAge_val_last_iff hm, activeAge_fresh_iff hr, activeAge_shift_iff hm, hi, hj, hr]
    all_goals omega
  · simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
      unusedAge_val_not_last, activeAge_not_from_unused hr]
  · rfl
  · rfl
  · simp [agePermutation, ageCoordinate, slowRegisterMatrix, redundantExtension,
      unusedAgeShift, unusedAge_val_not_last]

end Decomposition

theorem unusedAgeShift_charpoly (m r ν : ℕ) (hm : 0 < m) :
    (unusedAgeShift m r ν).charpoly = X ^ Fintype.card (UnusedAge m r ν) := by
  classical
  have ht : (unusedAgeShift m r ν).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i.val.val < j.val.val := hij
    change (if i.val.val = j.val.val + m then (1 : ℂ) else 0) = 0
    rw [if_neg (by omega)]
  rw [Matrix.charpoly, Matrix.det_of_lowerTriangular _ ht.charmatrix]
  simp [Matrix.charmatrix_apply_eq, unusedAgeShift, Nat.ne_of_gt hm,
    show ∀ i : UnusedAge m r ν, i.val.val ≠ i.val.val + m by
    intro i; omega]

theorem unusedAgeShift_nilpotent (m r ν : ℕ) (hm : 0 < m) :
    IsNilpotent (unusedAgeShift m r ν) := by
  classical
  refine ⟨Fintype.card (UnusedAge m r ν), ?_⟩
  have h := Matrix.aeval_self_charpoly (unusedAgeShift m r ν)
  rw [unusedAgeShift_charpoly m r ν hm] at h
  simpa using h

theorem unusedAge_card (m r ν : ℕ) (hm : 0 < m) :
    Fintype.card (UnusedAge m r ν) = r + m * ν + 1 - (ν + 1) := by
  have h := Fintype.card_congr (agePermutation Empty m r ν hm)
  simp only [Fintype.card_sum, Fintype.card_empty, Fintype.card_fin, zero_add] at h
  omega

theorem slowRegister_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m r ν : ℕ) (hm : 0 < m) (hr : r < m) :
    (slowRegisterMatrix A B C D m (r + m * ν + 1)).charpoly =
      X ^ (r + m * ν + 1 - (ν + 1)) *
        (retainedClosure A B (C (m - 1 - r)) (D (m - 1 - r)) ν).charpoly := by
  classical
  have h := congrArg Matrix.charpoly (slowRegister_permuted A B C D m r ν hm hr)
  have hp : ((slowRegisterMatrix A B C D m (r + m * ν + 1)).submatrix
      (agePermutation n m r ν hm) (agePermutation n m r ν hm)).charpoly =
      (slowRegisterMatrix A B C D m (r + m * ν + 1)).charpoly := by
    exact Matrix.charpoly_reindex (agePermutation n m r ν hm).symm _
  rw [hp, redundantExtension_charpoly _ _ _ (unusedAgeShift_nilpotent m r ν hm),
    unusedAge_card m r ν hm] at h
  exact h

/-- Every positive physical delay is covered, including offsets and delays shorter than a frame. -/
theorem slowRegister_charpoly_for_delay {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    (slowRegisterMatrix A B C D m d).charpoly =
      X ^ (d - ((d - 1) / m + 1)) *
        (retainedClosure A B (C (m - 1 - (d - 1) % m))
          (D (m - 1 - (d - 1) % m)) ((d - 1) / m)).charpoly := by
  have hr : (d - 1) % m < m := Nat.mod_lt _ hm
  have hdim : (d - 1) % m + m * ((d - 1) / m) + 1 = d := by
    have h := Nat.mod_add_div (d - 1) m
    omega
  have h := slowRegister_charpoly A B C D m ((d - 1) % m) ((d - 1) / m) hm hr
  rw [hdim] at h
  exact h

/-- One genuine fast-sample shift: insert the current phase output at age one. -/
def registerShiftUpdate {d : ℕ} (η : Fin d → ℂ) (y : ℂ) (i : Fin d) : ℂ :=
  if h : i.val = 0 then y else η ⟨i.val - 1, by omega⟩

def registerEvolution {d : ℕ} (η : Fin d → ℂ) (y : ℕ → ℂ) : ℕ → (Fin d → ℂ)
  | 0 => η
  | k + 1 => registerShiftUpdate (registerEvolution η y k) (y k)

/-- Iterating the fast shift really gives the slow boundary's reversed fresh
outputs and the surviving old ages. No slow-register formula is assumed. -/
theorem registerEvolution_formula {d : ℕ} (η : Fin d → ℂ) (y : ℕ → ℂ)
    (k : ℕ) (i : Fin d) :
    registerEvolution η y k i =
      if h : i.val < k then y (k - 1 - i.val) else η ⟨i.val - k, by omega⟩ := by
  induction k generalizing i with
  | zero => simp [registerEvolution]
  | succ k ih =>
    by_cases hi : i.val = 0
    · simp [registerEvolution, registerShiftUpdate, hi]
    · simp only [registerEvolution, registerShiftUpdate, dif_neg hi]
      rw [ih]
      by_cases hk : i.val < k + 1
      · have hpred : i.val - 1 < k := by omega
        simp only [hpred, dif_pos hk, dif_pos, Fin.val_mk]
        congr 1
        omega
      · have hpred : ¬i.val - 1 < k := by omega
        simp only [hpred, dif_neg hk, dif_neg, Fin.val_mk, dite_false]
        congr 1
        apply Fin.ext
        change i.val - 1 - k = i.val - (k + 1)
        omega

def lastAge (d : ℕ) (hd : 0 < d) : Fin d := ⟨d - 1, by omega⟩

theorem lastAge_iff {d : ℕ} (hd : 0 < d) (j : Fin d) :
    j.val + 1 = d ↔ j = lastAge d hd := by
  constructor
  · intro h; apply Fin.ext; dsimp [lastAge]; omega
  · intro h; subst j; dsimp [lastAge]; omega

theorem sum_selectLast {d : ℕ} (hd : 0 < d) (b : ℂ) (η : Fin d → ℂ) :
    (∑ j : Fin d, (if j.val + 1 = d then b else 0) * η j) = b * η (lastAge d hd) := by
  simp [lastAge_iff hd, ite_mul]

theorem sum_registerShift {d : ℕ} (m : ℕ) (η : Fin d → ℂ) (i : Fin d) :
    (∑ j : Fin d, (if i.val = j.val + m then (1 : ℂ) else 0) * η j) =
      if h : i.val < m then 0 else η ⟨i.val - m, by omega⟩ := by
  classical
  by_cases hi : i.val < m
  · have hn : ∀ j : Fin d, i.val ≠ j.val + m := by intro j; omega
    simp [hi, hn]
  · let j₀ : Fin d := ⟨i.val - m, by omega⟩
    have hj : ∀ j : Fin d, i.val = j.val + m ↔ j = j₀ := by
      intro j
      constructor
      · intro h; apply Fin.ext; dsimp [j₀]; omega
      · rintro rfl; dsimp [j₀]; omega
    simp [hj, hi, ite_mul, j₀]

/-- Identification with the concrete fast-sample shift recursion. The input to
the exposed subsystem is the old last age, held over the complete frame. -/
theorem slowRegisterMatrix_mulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m d : ℕ) (hd : 0 < d) (x : n → ℂ) (η : Fin d → ℂ) :
    slowRegisterMatrix A B C D m d *ᵥ Sum.elim x η =
      Sum.elim
        (fun i => (A *ᵥ x) i + B i () * η (lastAge d hd))
        (registerEvolution η
          (fun j => (C j *ᵥ x) () + D j () () * η (lastAge d hd)) m) := by
  classical
  rw [slowRegisterMatrix, Matrix.fromBlocks_mulVec]
  ext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [sum_selectLast hd]
    rfl
  | inr i =>
    simp only [Sum.elim_inr, Pi.add_apply]
    rw [registerEvolution_formula]
    by_cases hi : i.val < m
    · simp only [Matrix.mulVec, dotProduct, hi, if_true, true_and, dif_pos,
        add_mul, Finset.sum_add_distrib]
      rw [sum_selectLast hd, sum_registerShift]
      simp [hi]
    · simp only [Matrix.mulVec, dotProduct, hi, if_false, false_and, zero_add,
        zero_mul, Finset.sum_const_zero, dif_neg]
      rw [sum_registerShift]
      simp [hi]

end Article15
end
end CombinedSource10

/-! Source module Article15.CausalArchitecture -/
section CombinedSource11

/-! The exposed phase matrices and the full delay register are derived from
the independent sample-compute-hold recursion, including every initial state.
-/
noncomputable section
namespace Article15
open Matrix
open scoped BigOperators

structure CausalData (g i : Type*) where
  Ag : Matrix g g ℂ
  Bg : Matrix g Unit ℂ
  AI : Matrix i i ℂ
  BI : Matrix i Unit ℂ
  Du : Matrix Unit Unit ℂ
  alpha : Matrix Unit Unit ℂ
  Cg : Matrix Unit g ℂ
  Cu : Matrix Unit i ℂ
  Cs : Matrix Unit i ℂ
  Cp : Matrix Unit g ℂ

namespace CausalData
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

def control (D : CausalData g i) (xg : g → ℂ) (xi : i → ℂ) (w : Unit → ℂ) : Unit → ℂ :=
  D.Cu *ᵥ xi + D.Du *ᵥ (D.alpha *ᵥ (w + D.Cg *ᵥ xg - D.Cs *ᵥ xi))

def exposedA (D : CausalData g i) (m : ℕ) : Matrix (g ⊕ i) (g ⊕ i) ℂ :=
  scheduledMonodromy D.Ag D.Bg D.AI D.BI D.Du D.alpha D.Cg D.Cu D.Cs m

def exposedB (D : CausalData g i) (m : ℕ) : Matrix (g ⊕ i) Unit ℂ :=
  Matrix.fromRows (liftedInputMatrix D.Ag D.Bg m * D.Du * D.alpha) (D.BI * D.alpha)

def controlMatrix (D : CausalData g i) : Matrix Unit (g ⊕ i) ℂ :=
  Matrix.fromCols (D.Du * D.alpha * D.Cg) (D.Cu - D.Du * D.alpha * D.Cs)

def controlReference (D : CausalData g i) : Matrix Unit Unit ℂ := D.Du * D.alpha

def phaseBase (D : CausalData g i) (j : ℕ) : Matrix Unit (g ⊕ i) ℂ :=
  Matrix.fromCols (D.Cp * D.Ag ^ j) 0

def phaseBeta (D : CausalData g i) (j : ℕ) : Matrix Unit Unit ℂ :=
  D.Cp * liftedInputMatrix D.Ag D.Bg j

def phaseC (D : CausalData g i) (j : ℕ) : Matrix Unit (g ⊕ i) ℂ :=
  D.phaseBase j + D.phaseBeta j * D.controlMatrix

def phaseD (D : CausalData g i) (j : ℕ) : Matrix Unit Unit ℂ :=
  D.phaseBeta j * D.controlReference

omit [DecidableEq g] [DecidableEq i] in
theorem control_matrix_action (D : CausalData g i)
    (xg : g → ℂ) (xi : i → ℂ) (w : Unit → ℂ) :
    D.controlMatrix *ᵥ Sum.elim xg xi + D.controlReference *ᵥ w = D.control xg xi w := by
  rw [controlMatrix, Matrix.fromCols_mulVec_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, controlReference, control,
    Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

omit [DecidableEq i] in
theorem exposed_update (D : CausalData g i) (m : ℕ)
    (xg : g → ℂ) (xi : i → ℂ) (w : Unit → ℂ) :
    D.exposedA m *ᵥ Sum.elim xg xi + D.exposedB m *ᵥ w =
      Sum.elim (heldEvolution D.Ag D.Bg (D.control xg xi w) xg m)
        (D.AI *ᵥ xi + D.BI *ᵥ (D.alpha *ᵥ (w + D.Cg *ᵥ xg - D.Cs *ᵥ xi))) := by
  rw [exposedA, scheduledMonodromy, exposedB, closedMonodromy_reference_update,
    heldEvolution_matrix_formula]
  rfl

theorem phase_output (D : CausalData g i) (j : ℕ)
    (xg : g → ℂ) (xi : i → ℂ) (w : Unit → ℂ) :
    D.phaseC j *ᵥ Sum.elim xg xi + D.phaseD j *ᵥ w =
      D.Cp *ᵥ heldEvolution D.Ag D.Bg (D.control xg xi w) xg j := by
  rw [phaseC, phaseD, phase_output_matrices, control_matrix_action, held_phase_output,
    phaseBase, Matrix.fromCols_mulVec_sumElim]
  simp [phaseBeta]

/-- Independent one-frame update: the control is computed once; the fast
plant and raw one-sample register evolve for m steps before the next update. -/
def frameStep (D : CausalData g i) (m d : ℕ) (hd : 0 < d)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin d → ℂ) : (g ⊕ i) ⊕ Fin d → ℂ :=
  let w : Unit → ℂ := fun _ => η (lastAge d hd)
  let u := D.control xg xi w
  Sum.elim
    (Sum.elim (heldEvolution D.Ag D.Bg u xg m)
      (D.AI *ᵥ xi + D.BI *ᵥ (D.alpha *ᵥ (w + D.Cg *ᵥ xg - D.Cs *ᵥ xi))))
    (registerEvolution η (fun j => (D.Cp *ᵥ heldEvolution D.Ag D.Bg u xg j) ()) m)

/-- The complete exposed-register matrix is the actual causal frame update,
with arbitrary initial plant, controller, and every register age. -/
theorem slowRegister_causal_step (D : CausalData g i) (m d : ℕ) (hd : 0 < d)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin d → ℂ) :
    slowRegisterMatrix (D.exposedA m) (D.exposedB m) D.phaseC D.phaseD m d *ᵥ
      Sum.elim (Sum.elim xg xi) η = D.frameStep m d hd xg xi η := by
  let w : Unit → ℂ := fun _ => η (lastAge d hd)
  rw [slowRegisterMatrix_mulVec _ _ _ _ _ _ hd]
  have hB : (fun k => (D.exposedA m *ᵥ Sum.elim xg xi) k +
      D.exposedB m k () * η (lastAge d hd)) =
      D.exposedA m *ᵥ Sum.elim xg xi + D.exposedB m *ᵥ w := by
    ext k
    simp [Matrix.mulVec, dotProduct, w]
  have hY : (fun j => (D.phaseC j *ᵥ Sum.elim xg xi) () +
      D.phaseD j () () * η (lastAge d hd)) =
      fun j => (D.Cp *ᵥ heldEvolution D.Ag D.Bg (D.control xg xi w) xg j) () := by
    funext j
    have h := congrFun (D.phase_output j xg xi w) ()
    simpa [Matrix.mulVec, dotProduct, w] using h
  rw [hB, exposed_update, hY]
  rfl

/-- Literal one-fast-sample augmented plant and delay-register matrix. -/
def fastAug (D : CausalData g i) (d : ℕ) : Matrix (g ⊕ Fin d) (g ⊕ Fin d) ℂ :=
  Matrix.fromBlocks D.Ag 0
    (fun k j => if k.val = 0 then D.Cp () j else 0)
    (fun k l => if k.val = l.val + 1 then 1 else 0)

def fastInput (D : CausalData g i) (d : ℕ) : Matrix (g ⊕ Fin d) Unit ℂ :=
  Matrix.fromRows D.Bg 0

def augmentedOutput (D : CausalData g i) (d : ℕ) : Matrix Unit (g ⊕ Fin d) ℂ :=
  Matrix.fromCols D.Cg (fun _ j => if j.val + 1 = d then 1 else 0)

omit [Fintype i] [DecidableEq g] [DecidableEq i] in
theorem fastAug_action (D : CausalData g i) (d : ℕ)
    (xg : g → ℂ) (η : Fin d → ℂ) :
    D.fastAug d *ᵥ Sum.elim xg η =
      Sum.elim (D.Ag *ᵥ xg) (registerShiftUpdate η ((D.Cp *ᵥ xg) ())) := by
  rw [fastAug, Matrix.fromBlocks_mulVec]
  ext z
  cases z with
  | inl j => simp
  | inr k =>
    simp only [Sum.elim_inr, Pi.add_apply, Function.comp_def, Sum.elim_inl]
    change (∑ j : g, (if k.val = 0 then D.Cp () j else 0) * xg j) +
      (∑ j : Fin d, (if k.val = j.val + 1 then (1:ℂ) else 0) * η j) = _
    rw [sum_registerShift]
    by_cases hk : k.val = 0
    · simp [registerShiftUpdate, hk, Matrix.mulVec, dotProduct]
    · have hk1 : ¬k.val < 1 := by omega
      simp [registerShiftUpdate, hk, hk1]

omit [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i] in
theorem fastInput_action (D : CausalData g i) (d : ℕ) (u : Unit → ℂ) :
    D.fastInput d *ᵥ u = Sum.elim (D.Bg *ᵥ u) 0 := by
  simp [fastInput, Matrix.fromRows_mulVec]

omit [Fintype i] [DecidableEq g] [DecidableEq i] in
/-- The literal augmented fast matrix reproduces each raw register shift. -/
theorem augmented_fast_evolution (D : CausalData g i) (d : ℕ)
    (u : Unit → ℂ) (xg : g → ℂ) (η : Fin d → ℂ) (m : ℕ) :
    heldEvolution (D.fastAug d) (D.fastInput d) u (Sum.elim xg η) m =
      Sum.elim (heldEvolution D.Ag D.Bg u xg m)
        (registerEvolution η (fun j => (D.Cp *ᵥ heldEvolution D.Ag D.Bg u xg j) ()) m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [heldEvolution, ih, fastAug_action, fastInput_action]
    ext z
    cases z <;> simp [heldEvolution, registerEvolution]

omit [Fintype i] [DecidableEq g] [DecidableEq i] in
theorem augmentedOutput_action (D : CausalData g i) (d : ℕ) (hd : 0 < d)
    (xg : g → ℂ) (η : Fin d → ℂ) :
    D.augmentedOutput d *ᵥ Sum.elim xg η =
      D.Cg *ᵥ xg + (fun _ => η (lastAge d hd)) := by
  rw [augmentedOutput, Matrix.fromCols_mulVec_sumElim]
  congr 1
  ext u
  change (∑ j : Fin d, (if j.val + 1 = d then (1:ℂ) else 0) * η j) = _
  rw [sum_selectLast hd]
  simp

/-- Coordinate permutation: plant/controller/register becomes
plant/register/controller, the literal augmented fast/slow architecture. -/
def coordinatePermutation (d : ℕ) : ((g ⊕ i) ⊕ Fin d) ≃ ((g ⊕ Fin d) ⊕ i) where
  toFun
    | .inl (.inl z) => .inl (.inl z)
    | .inl (.inr z) => .inr z
    | .inr z => .inl (.inr z)
  invFun
    | .inl (.inl z) => .inl (.inl z)
    | .inl (.inr z) => .inr z
    | .inr z => .inl (.inr z)
  left_inv := by intro z; rcases z with (z | z) | z <;> rfl
  right_inv := by intro z; rcases z with (z | z) | z <;> rfl

/-- The original scheduled monodromy, built from the augmented fast matrix. -/
def augmentedMonodromy (D : CausalData g i) (m d : ℕ) :
    Matrix ((g ⊕ Fin d) ⊕ i) ((g ⊕ Fin d) ⊕ i) ℂ :=
  scheduledMonodromy (D.fastAug d) (D.fastInput d) D.AI D.BI
    D.Du D.alpha (D.augmentedOutput d) D.Cu D.Cs m

theorem augmentedMonodromy_causal_step (D : CausalData g i) (m d : ℕ) (hd : 0 < d)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin d → ℂ) :
    (D.augmentedMonodromy m d *ᵥ Sum.elim (Sum.elim xg η) xi) ∘
      coordinatePermutation (g := g) (i := i) d = D.frameStep m d hd xg xi η := by
  rw [augmentedMonodromy, scheduledMonodromy_step, augmentedOutput_action _ _ hd,
    augmented_fast_evolution]
  have hc : D.Cu *ᵥ xi + D.Du *ᵥ (D.alpha *ᵥ
      (D.Cg *ᵥ xg + (fun _ => η (lastAge d hd)) - D.Cs *ᵥ xi)) =
      D.control xg xi (fun _ => η (lastAge d hd)) := by
    rw [control, add_comm (D.Cg *ᵥ xg)]
  rw [hc]
  ext z
  rcases z with (z | z) | z <;> simp only [Function.comp_apply, coordinatePermutation,
    Equiv.coe_fn_mk, frameStep, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm (D.Cg *ᵥ xg)]

/-- Exact matrix identity, not merely an agreement on zero-initial responses.
This connects the original fast-register architecture to the retained-chain
characteristic polynomial via the proved age permutation in DelayResidues. -/
theorem augmentedMonodromy_eq_slowRegister (D : CausalData g i) (m d : ℕ) (hd : 0 < d) :
    (D.augmentedMonodromy m d).submatrix
      (coordinatePermutation (g := g) (i := i) d)
      (coordinatePermutation (g := g) (i := i) d) =
    slowRegisterMatrix (D.exposedA m) (D.exposedB m) D.phaseC D.phaseD m d := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : ((g ⊕ i) ⊕ Fin d) → ℂ := Pi.single j (1:ℂ)
  let xg : g → ℂ := fun k => v (.inl (.inl k))
  let xi : i → ℂ := fun k => v (.inl (.inr k))
  let η : Fin d → ℂ := fun k => v (.inr k)
  have hv : v = Sum.elim (Sum.elim xg xi) η := by
    funext z
    rcases z with (z | z) | z <;> rfl
  change _ *ᵥ v = _ *ᵥ v
  rw [Matrix.submatrix_mulVec_equiv, hv]
  have hp : (Sum.elim (Sum.elim xg xi) η) ∘
      (coordinatePermutation (g := g) (i := i) d).symm = Sum.elim (Sum.elim xg η) xi := by
    funext z
    rcases z with (z | z) | z <;> rfl
  rw [hp, augmentedMonodromy_causal_step _ _ _ hd, slowRegister_causal_step _ _ _ hd]

/-- Public name matching the manuscript's original full-register monodromy. -/
abbrev originalMonodromy (D : CausalData g i) (m d : ℕ) := D.augmentedMonodromy m d

/-- Characteristic polynomial preservation for the literal causal architecture. -/
theorem originalMonodromy_charpoly (D : CausalData g i) (m d : ℕ) (hd : 0 < d) :
    (D.originalMonodromy m d).charpoly =
      (slowRegisterMatrix (D.exposedA m) (D.exposedB m) D.phaseC D.phaseD m d).charpoly := by
  have h := congrArg Matrix.charpoly (D.augmentedMonodromy_eq_slowRegister m d hd)
  have hp : ((D.augmentedMonodromy m d).submatrix
      (coordinatePermutation (g := g) (i := i) d)
      (coordinatePermutation (g := g) (i := i) d)).charpoly =
      (D.augmentedMonodromy m d).charpoly :=
    Matrix.charpoly_reindex (coordinatePermutation (g := g) (i := i) d).symm _
  rw [hp] at h
  exact h

end CausalData
end Article15
end
end CombinedSource11

/-! Source module Article15.Nonuniform -/
section CombinedSource12

/-!
# Actual-root obstruction to a common decay rate

The radius below is the maximum modulus of the complex roots (multiplicity is
retained in the product argument). Zero numerator is explicitly excluded from
the lower-bound/limit theorem. Matrix identification is a separate charpoly
bridge; no list of hypothetical roots is postulated.
-/
noncomputable section
open Polynomial Filter
open scoped Topology NNReal Matrix
namespace Article15

/-- Maximum modulus of actual complex roots, with radius 0 for a constant. -/
def rootRadius (p : Polynomial ℂ) : ℝ :=
  ↑(p.roots.toFinset.sup fun z => ‖z‖₊)

lemma rootRadius_nonneg (p : Polynomial ℂ) : 0 ≤ rootRadius p := by
  exact NNReal.coe_nonneg _

lemma norm_le_rootRadius {p : Polynomial ℂ} {z : ℂ} (hz : z ∈ p.roots) :
    ‖z‖ ≤ rootRadius p := by
  exact_mod_cast (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
    (Multiset.mem_toFinset.mpr hz))

lemma rootRadius_lt_one {p : Polynomial ℂ} (hp : SchurStable p) :
    rootRadius p < 1 := by
  have h : p.roots.toFinset.sup (fun z => ‖z‖₊) < 1 := by
    apply (Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0) < 1)).mpr
    intro z hz
    exact_mod_cast hp z (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
  exact_mod_cast h

/-- The constant coefficient is the signed product of all actual roots. -/
theorem coeff_zero_le_radius_pow {p : Polynomial ℂ} (hp : p.Monic) :
    ‖p.coeff 0‖ ≤ rootRadius p ^ p.natDegree := by
  have hprod := Multiset.prod_le_pow_card (p.roots.map fun z => ‖z‖₊)
    (p.roots.toFinset.sup fun z => ‖z‖₊) (by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      exact Finset.le_sup (Multiset.mem_toFinset.mpr hz))
  have heq : ‖p.roots.prod‖₊ = (p.roots.map fun z => ‖z‖₊).prod :=
    map_multiset_prod (nnnormHom.toMonoidHom : ℂ →* ℝ≥0) p.roots
  rw [← heq, Multiset.card_map] at hprod
  have hcard : p.roots.card = p.natDegree := by
    simpa using (natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  rw [hcard] at hprod
  have hc := prod_roots_eq_coeff_zero_of_monic_of_splits hp (IsAlgClosed.splits p)
  rw [hc, norm_mul, norm_pow]
  simp only [norm_neg, norm_one, one_pow, one_mul]
  exact_mod_cast hprod

/-- Geometric-mean lower bound, including nonzero constant coefficient. -/
theorem rootRadius_lower_bound {p : Polynomial ℂ} (hp : p.Monic)
    (hdegree : p.natDegree ≠ 0) :
    ‖p.coeff 0‖ ^ ((p.natDegree : ℝ)⁻¹) ≤ rootRadius p := by
  have h := Real.rpow_le_rpow (norm_nonneg _) (coeff_zero_le_radius_pow hp)
    (by positivity : 0 ≤ (p.natDegree : ℝ)⁻¹)
  simpa [Real.pow_rpow_inv_natCast (rootRadius_nonneg p) hdegree] using h

/-- Removing the numerator's power of X gives exactly the nonzero-root factor. -/
theorem closure_factor (p ntilde : Polynomial ℂ) (ν s : ℕ) (hs : s ≤ ν) :
    closurePolynomial p (X ^ s * ntilde) ν =
      X ^ s * closurePolynomial p ntilde (ν - s) := by
  unfold closurePolynomial
  rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]

lemma closure_monic {p n : Polynomial ℂ} (hp : p.Monic)
    (hdegree : n.natDegree < p.natDegree + ν) :
    (closurePolynomial p n ν).Monic := by
  apply ((monic_X_pow ν).mul hp).sub_of_left
  apply degree_lt_degree
  simpa [natDegree_X_pow_mul ν hp.ne_zero] using hdegree

lemma closure_natDegree {p n : Polynomial ℂ} (hp : p.Monic)
    (hdegree : n.natDegree < p.natDegree + ν) :
    (closurePolynomial p n ν).natDegree = p.natDegree + ν := by
  unfold closurePolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow_mul ν hp.ne_zero]
  simpa [natDegree_X_pow_mul ν hp.ne_zero] using hdegree

lemma closure_coeff_zero (p n : Polynomial ℂ) (ν : ℕ) (hν : 0 < ν) :
    (closurePolynomial p n ν).coeff 0 = -n.coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp [closurePolynomial, zero_pow (Nat.ne_of_gt hν), ← coeff_zero_eq_eval_zero]

/-- Exact lower bound for the shifted, nontrivial phase numerator. -/
theorem delayed_rootRadius_lower_bound {p n : Polynomial ℂ} (hp : p.Monic)
    (ν : ℕ) (hν : 0 < ν) (hdegree : n.natDegree < p.natDegree + ν) :
    ‖n.coeff 0‖ ^ ((p.natDegree + ν : ℕ) : ℝ)⁻¹ ≤
      rootRadius (closurePolynomial p n ν) := by
  have hd := closure_natDegree hp hdegree
  have h := rootRadius_lower_bound (closure_monic hp hdegree)
    (by rw [hd]; omega)
  rw [hd, closure_coeff_zero p n ν hν, norm_neg] at h
  exact h

/-- The geometric-mean lower bound tends to one for every positive numerator
constant. The degree shift is arbitrary. -/
theorem geometric_mean_tendsto_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun ν : ℕ => c ^ (((k + ν : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hdeg : Tendsto (fun ν : ℕ => ((k + ν : ℕ) : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Nat.add_comm] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat k)
  have hi := tendsto_inv_atTop_zero.comp hdeg
  simpa using (Real.continuous_const_rpow hc.ne').continuousAt.tendsto.comp hi

/-- If these actual closure polynomials are Schur for all positive delays,
their root radius tends to one whenever the numerator constant is nonzero. -/
theorem delayed_rootRadius_tendsto_one {p n : Polynomial ℂ}
    (hp : p.Monic) (hdegree : n.natDegree ≤ p.natDegree)
    (hn : n.coeff 0 ≠ 0)
    (hschur : ∀ ν, 0 < ν → SchurStable (closurePolynomial p n ν)) :
    Tendsto (fun ν => rootRadius (closurePolynomial p n ν)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (geometric_mean_tendsto_one (norm_pos_iff.mpr hn) p.natDegree) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    exact delayed_rootRadius_lower_bound hp ν hν (by omega)
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    exact (rootRadius_lt_one (hschur ν hν)).le

/-- A common upper bound θ<1 contradicts the established limit. -/
theorem no_common_rootRadius_bound {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) {θ : ℝ} (hθ : θ < 1) :
    ¬ (∀ ν, r ν ≤ θ) := by
  intro h
  have : 1 ≤ θ := le_of_tendsto hr (Filter.Eventually.of_forall h)
  linarith

/-- Adding nilpotent zero roots changes neither root-radius nor the slow mode. -/
theorem rootRadius_X_pow_mul (p : Polynomial ℂ) (s : ℕ) :
    rootRadius (X ^ s * p) = rootRadius p := by
  by_cases hp : p = 0
  · simp [hp, rootRadius]
  have hprod : X ^ s * p ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hp
  apply le_antisymm
  · have h : (X ^ s * p).roots.toFinset.sup (fun z => ‖z‖₊) ≤
        p.roots.toFinset.sup (fun z => ‖z‖₊) := by
      apply Finset.sup_le
      intro z hz
      have he : (X ^ s * p).eval z = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
      simp only [eval_mul, eval_pow, eval_X] at he
      rcases mul_eq_zero.mp he with he | he
      · have hz0 : z = 0 := pow_eq_zero he
        simp [hz0]
      · exact Finset.le_sup (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he))
    exact_mod_cast h
  · have h : p.roots.toFinset.sup (fun z => ‖z‖₊) ≤
        (X ^ s * p).roots.toFinset.sup (fun z => ‖z‖₊) := by
      apply Finset.sup_le
      intro z hz
      have he : p.eval z = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
      apply Finset.le_sup
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hprod).mpr
      simp [he]
    exact_mod_cast h

/-- The geometric mean bound for a numerator with any vanishing order at zero. -/
theorem shifted_delayed_rootRadius_lower_bound {p n : Polynomial ℂ}
    (hp : p.Monic) (s ν : ℕ) (hν : s < ν)
    (hdegree : n.natDegree ≤ p.natDegree) :
    ‖n.coeff 0‖ ^ (((p.natDegree + (ν - s) : ℕ) : ℝ)⁻¹) ≤
      rootRadius (closurePolynomial p (X ^ s * n) ν) := by
  rw [closure_factor p n ν s hν.le, rootRadius_X_pow_mul]
  exact delayed_rootRadius_lower_bound hp (ν - s) (by omega) (by omega)

/-- Full vanishing-order version of the nonuniform phase-class limit. -/
theorem shifted_delayed_rootRadius_tendsto_one {p n : Polynomial ℂ}
    (hp : p.Monic) (s : ℕ) (hdegree : n.natDegree ≤ p.natDegree)
    (hn : n.coeff 0 ≠ 0)
    (hschur : ∀ ν, 0 < ν → SchurStable (closurePolynomial p (X ^ s * n) ν)) :
    Tendsto (fun ν => rootRadius (closurePolynomial p (X ^ s * n) ν)) atTop (𝓝 1) := by
  have hsmall : ∀ k, 0 < k → SchurStable (closurePolynomial p n k) := by
    intro k hk z hz
    apply hschur (k + s) (by omega) z
    rw [closure_factor p n (k + s) s (by omega)]
    simp [hz]
  have ht := (delayed_rootRadius_tendsto_one hp hdegree hn hsmall).comp
    (tendsto_sub_atTop_nat s)
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [eventually_ge_atTop s] with ν hν
  simp only [Function.comp_apply, closure_factor p n ν s hν, rootRadius_X_pow_mul]

/-- The actual spectral radius equals the root maximum of the characteristic
polynomial. This bridges the root-product proof to internal matrix dynamics. -/
theorem spectralRadius_eq_rootRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    spectralRadius ℂ A = ENNReal.ofReal (rootRadius A.charpoly) := by
  have hcoe : ENNReal.ofReal (rootRadius A.charpoly) =
      (A.charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ENNReal) := by
    simp [rootRadius]
  rw [hcoe]
  apply le_antisymm
  · unfold spectralRadius
    apply iSup₂_le
    intro z hz
    have hmem : z ∈ A.charpoly.roots := (mem_roots A.charpoly_monic.ne_zero).mpr
      ((mem_spectrum_iff_charpoly_eval A z).mp hz)
    exact_mod_cast (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
      (Multiset.mem_toFinset.mpr hmem))
  · apply Finset.sup_le
    intro z hz
    have hmem : z ∈ spectrum ℂ A := (mem_spectrum_iff_charpoly_eval A z).mpr
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
    exact le_iSup_of_le z (le_iSup_of_le hmem le_rfl)

/-- Actual matrix spectral radii inherit the proved nonuniform limit whenever
an exact characteristic identity has been established. Sizes may vary with ν. -/
theorem matrix_spectralRadius_tendsto_one {ι : ℕ → Type*}
    [∀ ν, Fintype (ι ν)] [∀ ν, DecidableEq (ι ν)]
    (A : (ν : ℕ) → Matrix (ι ν) (ι ν) ℂ)
    {p n : Polynomial ℂ} (hp : p.Monic) (s : ℕ)
    (hdegree : n.natDegree ≤ p.natDegree) (hn : n.coeff 0 ≠ 0)
    (hchar : ∀ ν, (A ν).charpoly = closurePolynomial p (X ^ s * n) ν)
    (hschur : ∀ ν, 0 < ν → SchurStable (A ν).charpoly) :
    Tendsto (fun ν => (spectralRadius ℂ (A ν)).toReal) atTop (𝓝 1) := by
  have ht := shifted_delayed_rootRadius_tendsto_one hp s hdegree hn
    (fun ν hν => by simpa only [← hchar] using hschur ν hν)
  convert ht using 1
  funext ν
  rw [spectralRadius_eq_rootRadius, ENNReal.toReal_ofReal (rootRadius_nonneg _), hchar]

/-- Nonuniform convergence for the explicit retained state realization, derived
from the small-gain hypotheses and the nonzero phase numerator. -/
theorem retainedClosure_spectralRadius_tendsto_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (s : ℕ) (n : Polynomial ℂ) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ (retainedClosure A B C D ν)).toReal)
      atTop (𝓝 1) := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hdegree : n.natDegree ≤ A.charpoly.natDegree := by
    have hd := phaseNumerator_natDegree_le A B C D
    rw [hnum, natDegree_X_pow_mul s hn0] at hd
    omega
  have hs : ∀ ν, 0 < ν → SchurStable (closurePolynomial A.charpoly (X ^ s * n) ν) := by
    intro ν hν
    rw [← hnum]
    exact closure_schur_of_transfer_bound hp (phaseNumerator_natDegree_le A B C D)
      hμ hbound ν hν
  have ht := (shifted_delayed_rootRadius_tendsto_one A.charpoly_monic s hdegree hn hs).comp
    (tendsto_add_atTop_nat 1)
  convert ht using 1
  funext ν
  rw [spectralRadius_eq_rootRadius, ENNReal.toReal_ofReal (rootRadius_nonneg _),
    retainedClosure_charpoly, hnum]
  rfl

/-- Nilpotent driven memory has exactly the same spectral radius, including
zero-radius degeneracies. -/
theorem redundantExtension_spectralRadius {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (R : Matrix κ ι ℂ) (N : Matrix κ κ ℂ)
    (hN : IsNilpotent N) :
    spectralRadius ℂ (redundantExtension A R N) = spectralRadius ℂ A := by
  rw [spectralRadius_eq_rootRadius, spectralRadius_eq_rootRadius,
    redundantExtension_charpoly A R N hN, rootRadius_X_pow_mul]

/-- The full explicit retained-plus-redundant matrix family has spectral radius
approaching one. The separate schedule/permutation theorem is needed to identify
this constructed family with a concrete fast-grid implementation. -/
theorem extendedClosure_spectralRadius_tendsto_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {κ : ℕ → Type*}
    [∀ ν, Fintype (κ ν)] [∀ ν, DecidableEq (κ ν)]
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ)
    (R : (ν : ℕ) → Matrix (κ ν) (ι ⊕ Fin (ν+1)) ℂ)
    (N : (ν : ℕ) → Matrix (κ ν) (κ ν) ℂ) (hN : ∀ ν, IsNilpotent (N ν))
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (s : ℕ) (n : Polynomial ℂ) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ
      (redundantExtension (retainedClosure A B C D ν) (R ν) (N ν))).toReal)
        atTop (𝓝 1) := by
  simpa only [redundantExtension_spectralRadius _ _ _ (hN _)] using
    retainedClosure_spectralRadius_tendsto_one A B C D hp hμ hbound s n hnum hn

/-- Every nonzero numerator has the vanishing-order factor used by the theorem. -/
theorem exists_zero_order_factor {n : Polynomial ℂ} (hn : n ≠ 0) :
    ∃ s : ℕ, ∃ q : Polynomial ℂ, n = X ^ s * q ∧ q.coeff 0 ≠ 0 := by
  have hd : X ^ n.natTrailingDegree ∣ n := X_pow_dvd_iff.mpr
    (fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
  obtain ⟨q, hq⟩ := hd
  refine ⟨n.natTrailingDegree, q, hq, ?_⟩
  have hc : n.coeff n.natTrailingDegree ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hn
  have he := coeff_X_pow_mul q n.natTrailingDegree 0
  rw [zero_add, ← hq] at he
  exact he.symm ▸ hc

/-- Explicit quantitative lower bound for the actual retained spectral radius. -/
theorem retainedClosure_spectralRadius_lower_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (s ν : ℕ) (n : Polynomial ℂ) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) (hν : s < ν + 1) :
    ‖n.coeff 0‖ ^ (((A.charpoly.natDegree + (ν + 1 - s) : ℕ) : ℝ)⁻¹) ≤
      (spectralRadius ℂ (retainedClosure A B C D ν)).toReal := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hdegree : n.natDegree ≤ A.charpoly.natDegree := by
    have hd := phaseNumerator_natDegree_le A B C D
    rw [hnum, natDegree_X_pow_mul s hn0] at hd
    omega
  rw [spectralRadius_eq_rootRadius, ENNReal.toReal_ofReal (rootRadius_nonneg _),
    retainedClosure_charpoly, hnum]
  exact shifted_delayed_rootRadius_lower_bound A.charpoly_monic s (ν+1) hν hdegree

/-- A scalar geometric bound forces its base below the claimed rate. -/
lemma base_le_of_power_bound {r q K : ℝ} (hq : 0 < q)
    (hb : ∀ n : ℕ, r ^ n ≤ K * q ^ n) : r ≤ q := by
  by_contra hh
  have hr : q < r := lt_of_not_ge hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K ((one_lt_div hq).mpr hr)
  have hle : (r / q) ^ n ≤ K := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hq n)).mpr (hb n)
  linarith

/-- A bound on every state trajectory forces each actual characteristic root
below the same geometric rate; the prefactor may depend on the matrix. -/
theorem root_norm_le_of_state_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C q : ℝ} (hq : 0 < q)
    (hb : ∀ (x : ι → ℂ) (k : ℕ) (i : ι),
      ‖((A ^ k) *ᵥ x) i‖ ≤ C * q ^ k * ‖x‖)
    {z : ℂ} (hz : A.charpoly.eval z = 0) : ‖z‖ ≤ q := by
  rw [charpoly_eval] at hz
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hev : A *ᵥ x = z • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
    exact (sub_eq_zero.mp he).symm
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hx (funext hh)
  apply base_le_of_power_bound (K := C * ‖x‖ / ‖x i‖) hq
  intro k
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hi)).mpr
  have hk := hb x k i
  rw [matrix_power_mulVec_eigen A x z hev] at hk
  simpa [Pi.smul_apply, norm_mul, norm_pow, mul_assoc, mul_comm, mul_left_comm] using hk

/-- The spectral-radius maximum inherits the same all-state geometric rate. -/
theorem spectralRadius_le_of_state_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C q : ℝ} (hq : 0 < q)
    (hb : ∀ (x : ι → ℂ) (k : ℕ) (i : ι),
      ‖((A ^ k) *ᵥ x) i‖ ≤ C * q ^ k * ‖x‖) :
    (spectralRadius ℂ A).toReal ≤ q := by
  rw [spectralRadius_eq_rootRadius, ENNReal.toReal_ofReal (rootRadius_nonneg _)]
  have hh : A.charpoly.roots.toFinset.sup (fun z => ‖z‖₊) ≤ ⟨q, hq.le⟩ := by
    apply Finset.sup_le
    intro z hz
    exact root_norm_le_of_state_rate A hq hb
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
  exact hh

/-- No common exponential rate below one can hold for a matrix family whose
actual spectral radii tend to one. Even matrix-dependent prefactors are allowed. -/
theorem no_common_state_exponential_rate {ι : ℕ → Type*}
    [∀ ν, Fintype (ι ν)] [∀ ν, DecidableEq (ι ν)]
    (A : (ν : ℕ) → Matrix (ι ν) (ι ν) ℂ)
    (hr : Tendsto (fun ν => (spectralRadius ℂ (A ν)).toReal) atTop (𝓝 1))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ (∀ ν, ∃ C : ℝ, ∀ (x : ι ν → ℂ) (k : ℕ) (i : ι ν),
      ‖(((A ν) ^ k) *ᵥ x) i‖ ≤ C * q ^ k * ‖x‖) := by
  intro h
  apply no_common_rootRadius_bound hr hq1
  intro ν
  obtain ⟨C, hb⟩ := h ν
  exact spectralRadius_le_of_state_rate (A ν) hq0 hb

end Article15
end
end CombinedSource12

/-! Source module Article15.WholeDelay -/
section CombinedSource13

/-! End-to-end connections for the actual age-indexed fast delay register.
The full matrix is identified with genuine m successive fast shifts in
`slowRegisterMatrix_mulVec`; its retained phase closure and nilpotent states
are derived by `slowRegister_permuted`. This file does not assume either the
spectral identity or internal stability. -/
noncomputable section
namespace Article15
open Matrix Polynomial Filter
open scoped Topology NNReal ENNReal
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Proposition 5.1: exact spectral-radius equality for every positive physical delay. -/
theorem slowRegister_spectralRadius_eq
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    spectralRadius ℂ (slowRegisterMatrix A B C D m d) =
      spectralRadius ℂ (retainedClosure A B (C (m - 1 - (d - 1) % m))
        (D (m - 1 - (d - 1) % m)) ((d - 1) / m)) :=
  spectralRadius_eq_of_charpoly_factor _ _ _
    (slowRegister_charpoly_for_delay A B C D m d hm hd)

/-- Theorem 5.2 for the actual full age-indexed register, including every
constant offset and every redundant initial memory state. -/
theorem full_delay_schur
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    SchurStable (slowRegisterMatrix A B C D m d).charpoly := by
  rw [slowRegister_charpoly_for_delay A B C D m d hm hd]
  apply schur_X_pow_mul
  apply retainedClosure_schur_of_small_gain A B _ _ hA hμ
  exact hphase _ (by omega)

/-- Quantitative internal state decay of the full physical register.
Constants may depend on the chosen delay, as required by Theorem 5.6. -/
theorem full_delay_internal_exponential
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
      ∀ (x : n ⊕ Fin d → ℂ) (ℓ : ℕ) (i : n ⊕ Fin d),
        ‖((slowRegisterMatrix A B C D m d ^ ℓ) *ᵥ x) i‖ ≤ K * q ^ ℓ * ‖x‖ :=
  state_exponential_of_charpoly_schur _
    (full_delay_schur A B C D m hm hA hμ hphase d hd)

/-- The same result in original fast time, for the finite intersample
reconstruction supplied by the causal lifting theorem. -/
theorem full_delay_fast_exponential
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d)
    (R : Fin m → Matrix (n ⊕ Fin d) (n ⊕ Fin d) ℂ) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : n ⊕ Fin d → ℂ) (k : ℕ),
        ‖reconstructedTrajectory hm R (slowRegisterMatrix A B C D m d) x k‖
          ≤ K * θ ^ k * ‖x‖ :=
  reconstructedTrajectory_exponential hm R _
    (full_delay_schur A B C D m hm hA hμ hphase d hd)

/-- Parameterization of one phase by a nonnegative extra whole-frame delay. -/
def phasePhysicalDelay (m j ν : ℕ) : ℕ := (m - 1 - j) + m * ν + 1

lemma phasePhysicalDelay_eq (m j ν : ℕ) (hj : j < m) :
    phasePhysicalDelay m j ν = m * (ν+1) - j := by
  unfold phasePhysicalDelay
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact whole-register radius in a fixed phase; no redundant mode is omitted. -/
theorem phase_full_register_radius
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j ν : ℕ) (hm : 0 < m) (hj : j < m) :
    spectralRadius ℂ (slowRegisterMatrix A B C D m (phasePhysicalDelay m j ν)) =
      spectralRadius ℂ (retainedClosure A B (C j) (D j) ν) := by
  have h := slowRegister_charpoly A B C D m (m - 1 - j) ν hm (by omega)
  have hjj : m - 1 - (m - 1 - j) = j := by omega
  rw [hjj] at h
  exact spectralRadius_eq_of_charpoly_factor _ _ _ h

/-- Theorem 5.6's quantitative bound for the genuine full physical register. -/
theorem full_phase_radius_lower_bound
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (s ν : ℕ) (ntilde : Polynomial ℂ)
    (hnum : phaseNumerator A B (C j) (D j) = X ^ s * ntilde)
    (hn : ntilde.coeff 0 ≠ 0) (hν : s < ν+1) :
    ‖ntilde.coeff 0‖ ^ (((A.charpoly.natDegree + (ν+1-s) : ℕ) : ℝ)⁻¹) ≤
      (spectralRadius ℂ (slowRegisterMatrix A B C D m (phasePhysicalDelay m j ν))).toReal := by
  rw [phase_full_register_radius A B C D m j ν hm hj]
  exact retainedClosure_spectralRadius_lower_bound A B (C j) (D j) s ν ntilde hnum hn hν

/-- The full physical family, not only its reduced transfer, has radius tending
to one in each nontrivial phase class. -/
theorem full_phase_radius_tendsto_one
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (hnonzero : phaseNumerator A B (C j) (D j) ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ
      (slowRegisterMatrix A B C D m (phasePhysicalDelay m j ν))).toReal)
      atTop (𝓝 1) := by
  obtain ⟨s, ntilde, hnum, hn⟩ := exists_zero_order_factor hnonzero
  simpa only [phase_full_register_radius A B C D m j _ hm hj] using
    retainedClosure_spectralRadius_tendsto_one A B (C j) (D j)
      hA hμ hphase s ntilde hnum hn

/-- No delay-independent internal exponential rate below one is possible,
even if the prefactor is allowed to depend on the physical delay. -/
theorem full_phase_no_common_exponential_rate
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (hnonzero : phaseNumerator A B (C j) (D j) ≠ 0)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ (∀ ν, ∃ K : ℝ, ∀ (x : n ⊕ Fin (phasePhysicalDelay m j ν) → ℂ)
      (ℓ : ℕ) (i : n ⊕ Fin (phasePhysicalDelay m j ν)),
      ‖((slowRegisterMatrix A B C D m (phasePhysicalDelay m j ν) ^ ℓ) *ᵥ x) i‖
        ≤ K * q ^ ℓ * ‖x‖) :=
  no_common_state_exponential_rate _
    (full_phase_radius_tendsto_one A B C D m j hm hj hA hμ hphase hnonzero) hq0 hq1


lemma phasePhysicalDelay_pred (m j ν : ℕ) (hj : j < m) (hν : 0 < ν) :
    phasePhysicalDelay m j (ν-1) = m * ν - j := by
  rw [phasePhysicalDelay_eq m j (ν-1) hj, Nat.sub_add_cancel (by omega : 1 ≤ ν)]

/-- The lower bound in the manuscript's exact delay parameter d=m*nu-j. -/
theorem full_phase_radius_lower_bound_manuscript
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (s ν : ℕ) (ntilde : Polynomial ℂ)
    (hnum : phaseNumerator A B (C j) (D j) = X ^ s * ntilde)
    (hn : ntilde.coeff 0 ≠ 0) (hν : s < ν) :
    ‖ntilde.coeff 0‖ ^ (((A.charpoly.natDegree + (ν-s) : ℕ) : ℝ)⁻¹) ≤
      (spectralRadius ℂ (slowRegisterMatrix A B C D m (m * ν - j))).toReal := by
  have hpos : 0 < ν := by omega
  have hνid : ν - 1 + 1 = ν := Nat.sub_add_cancel (by omega)
  have hb := full_phase_radius_lower_bound A B C D m j hm hj s (ν-1) ntilde hnum hn
    (by omega)
  rw [hνid, phasePhysicalDelay_pred m j ν hj hpos] at hb
  exact hb

/-- The original manuscript index nu (without a shifted parameter) has the
same full internal spectral-radius limit. -/
theorem full_phase_radius_tendsto_one_manuscript
    (A : Matrix n n ℂ) (B : Matrix n Unit ℂ)
    (C : ℕ → Matrix Unit n ℂ) (D : ℕ → Matrix Unit Unit ℂ)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (hA : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (hnonzero : phaseNumerator A B (C j) (D j) ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ
      (slowRegisterMatrix A B C D m (m * ν - j))).toReal) atTop (𝓝 1) := by
  have ht := (full_phase_radius_tendsto_one A B C D m j hm hj hA hμ hphase hnonzero).comp
    (tendsto_sub_atTop_nat 1)
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [eventually_gt_atTop 0] with ν hν
  simp only [Function.comp_apply]
  rw [phasePhysicalDelay_pred m j ν hj hν]

namespace CausalData
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

/-- The literal augmented-fast monodromy, with the original state order, has
exactly the full exposed-register characteristic polynomial. -/
theorem original_radius_eq_slowRegister (D : CausalData g i)
    (m d : ℕ) (hd : 0 < d) :
    spectralRadius ℂ (D.originalMonodromy m d) =
      spectralRadius ℂ (slowRegisterMatrix (D.exposedA m) (D.exposedB m)
        D.phaseC D.phaseD m d) := by
  apply spectralRadius_eq_of_charpoly_factor _ _ 0
  simpa using D.originalMonodromy_charpoly m d hd

/-- Proposition 5.1 for the original Phi_d, derived from the independently
iterated augmented fast plant and delay register. -/
theorem original_spectral_identity (D : CausalData g i)
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    (D.originalMonodromy m d).charpoly =
      X ^ (d - ((d-1)/m+1)) *
        (retainedClosure (D.exposedA m) (D.exposedB m)
          (D.phaseC (m-1-(d-1)%m)) (D.phaseD (m-1-(d-1)%m)) ((d-1)/m)).charpoly := by
  rw [D.originalMonodromy_charpoly m d hd]
  exact slowRegister_charpoly_for_delay _ _ _ _ m d hm hd

theorem original_spectral_radius_identity (D : CausalData g i)
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    spectralRadius ℂ (D.originalMonodromy m d) =
      spectralRadius ℂ (retainedClosure (D.exposedA m) (D.exposedB m)
        (D.phaseC (m-1-(d-1)%m)) (D.phaseD (m-1-(d-1)%m)) ((d-1)/m)) :=
  spectralRadius_eq_of_charpoly_factor _ _ _ (D.original_spectral_identity m d hm hd)

/-- Theorem 5.2 for literal Phi_d. The only analytic hypotheses are the paper's
stable exposed block and strict finite-phase frequency bound. -/
theorem original_all_delay_schur (D : CausalData g i)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable (D.exposedA m).charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j)).eval z /
        (D.exposedA m).charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) : SchurStable (D.originalMonodromy m d).charpoly := by
  rw [D.originalMonodromy_charpoly m d hd]
  exact full_delay_schur _ _ _ _ m hm hA hμ hphase d hd

/-- All initial fast, slow and physical delay-register states decay exponentially. -/
theorem original_all_delay_state_exponential (D : CausalData g i)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable (D.exposedA m).charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j)).eval z /
        (D.exposedA m).charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
      ∀ (x : (g ⊕ Fin d) ⊕ i → ℂ) (ℓ : ℕ) (k : (g ⊕ Fin d) ⊕ i),
        ‖(((D.originalMonodromy m d) ^ ℓ) *ᵥ x) k‖ ≤ K * q ^ ℓ * ‖x‖ :=
  state_exponential_of_charpoly_schur _ (D.original_all_delay_schur m hm hA hμ hphase d hd)


/-- Original fast-time exponential stability with the concrete intersample
maps of the augmented physical plant and raw delay register. -/
theorem original_all_delay_fast_exponential (D : CausalData g i)
    (m : ℕ) (hm : 0 < m) (hA : SchurStable (D.exposedA m).charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ j < m, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j)).eval z /
        (D.exposedA m).charpoly.eval z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : (g ⊕ Fin d) ⊕ i → ℂ) (k : ℕ),
        ‖reconstructedTrajectory hm
          (fun j => causalIntersample (D.fastAug d) (D.fastInput d) D.Du D.alpha
            (D.augmentedOutput d) D.Cu D.Cs j.val)
          (D.originalMonodromy m d) x k‖ ≤ K * θ ^ k * ‖x‖ :=
  reconstructedTrajectory_exponential hm _ _
    (D.original_all_delay_schur m hm hA hμ hphase d hd)

/-- Theorem 5.6 lower bound for the original full matrix at d=m*nu-j. -/
theorem original_full_phase_lower_bound (D : CausalData g i)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (s ν : ℕ)
    (ntilde : Polynomial ℂ)
    (hnum : phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j) = X ^ s * ntilde)
    (hn : ntilde.coeff 0 ≠ 0) (hν : s < ν) :
    ‖ntilde.coeff 0‖ ^ ((((D.exposedA m).charpoly.natDegree + (ν-s) : ℕ) : ℝ)⁻¹) ≤
      (spectralRadius ℂ (D.originalMonodromy m (m*ν-j))).toReal := by
  have hd : 0 < m*ν-j := by
    have hν1 : 1 ≤ ν := by omega
    have hh := Nat.mul_le_mul_left m hν1
    omega
  rw [D.original_radius_eq_slowRegister m (m*ν-j) hd]
  exact full_phase_radius_lower_bound_manuscript _ _ _ _ m j hm hj s ν ntilde hnum hn hν

/-- The original Phi_(m*nu-j) radius approaches one. Zero-order factors are
extracted from every nonzero numerator, rather than assumed to be absent. -/
theorem original_full_phase_limit (D : CausalData g i)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (hA : SchurStable (D.exposedA m).charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j)).eval z /
        (D.exposedA m).charpoly.eval z‖ ≤ μ)
    (hnonzero : phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j) ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ (D.originalMonodromy m (m*ν-j))).toReal)
      atTop (𝓝 1) := by
  have ht := full_phase_radius_tendsto_one_manuscript (D.exposedA m) (D.exposedB m)
    D.phaseC D.phaseD m j hm hj hA hμ hphase hnonzero
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [eventually_gt_atTop 0] with ν hν
  have hd : 0 < m*ν-j := by
    have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hν)
    omega
  rw [D.original_radius_eq_slowRegister m (m*ν-j) hd]

/-- No common internal rate below one exists for the literal original matrices. -/
theorem original_full_phase_no_common_rate (D : CausalData g i)
    (m j : ℕ) (hm : 0 < m) (hj : j < m) (hA : SchurStable (D.exposedA m).charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hphase : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j)).eval z /
        (D.exposedA m).charpoly.eval z‖ ≤ μ)
    (hnonzero : phaseNumerator (D.exposedA m) (D.exposedB m) (D.phaseC j) (D.phaseD j) ≠ 0)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ (∀ ν, 0 < ν → ∃ K : ℝ, ∀ (x : (g ⊕ Fin (m*ν-j)) ⊕ i → ℂ)
      (ℓ : ℕ) (k : (g ⊕ Fin (m*ν-j)) ⊕ i),
      ‖(((D.originalMonodromy m (m*ν-j)) ^ ℓ) *ᵥ x) k‖ ≤ K * q ^ ℓ * ‖x‖) := by
  intro h
  have hbounded : ∀ᶠ ν : ℕ in atTop,
      (spectralRadius ℂ (D.originalMonodromy m (m*ν-j))).toReal ≤ q := by
    filter_upwards [eventually_gt_atTop 0] with ν hν
    obtain ⟨K, hK⟩ := h ν hν
    exact spectralRadius_le_of_state_rate _ hq0 hK
  have hlim := D.original_full_phase_limit m j hm hj hA hμ hphase hnonzero
  have hle : 1 ≤ q := le_of_tendsto hlim hbounded
  exact (not_le_of_gt hq1) hle
end CausalData
end Article15
end
end CombinedSource13

/-! Source module Article15.Storage -/
section CombinedSource14

/-!
# Strict storage implies internal eigenvalue and frequency inequalities

The main analytic statements use a positive homogeneous quadratic storage and
the strict dissipation inequality. The matrix bridge below constructs that
storage from a concrete positive definite Hermitian matrix. No controllability,
observability, or common storage matrix across phases is assumed.
-/
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
namespace Article15

section AbstractStorage
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Only the properties of a positive quadratic form used by the proof. -/
structure PositiveStorage (V : E → ℝ) : Prop where
  positive : ∀ x, x ≠ 0 → 0 < V x
  homogeneous : ∀ (z : ℂ) x, V (z • x) = ‖z‖ ^ 2 * V x

/-- Strict quadratic dissipation for one exposed phase. -/
def StrictDissipation (V : E → ℝ) (A : E →ₗ[ℂ] E)
    (B : E) (C : E →ₗ[ℂ] ℂ) (D : ℂ) (μ : ℝ) : Prop :=
  ∀ x w, x ≠ 0 ∨ w ≠ 0 →
    V (A x + w • B) - V x + ‖C x + D * w‖ ^ 2 - μ ^ 2 * ‖w‖ ^ 2 < 0

/-- The Lyapunov block controls every eigenvector, including unobservable states. -/
theorem storage_eigenvalue_lt_one {V : E → ℝ} {A : E →ₗ[ℂ] E}
    {B : E} {C : E →ₗ[ℂ] ℂ} {D : ℂ} {μ : ℝ}
    (hV : PositiveStorage V) (hL : StrictDissipation V A B C D μ)
    {z : ℂ} {x : E} (hx : x ≠ 0) (heigen : A x = z • x) : ‖z‖ < 1 := by
  have hd := hL x 0 (Or.inl hx)
  simp only [zero_smul, add_zero, mul_zero, norm_zero, zero_pow (by omega : 2 ≠ 0),
    sub_zero] at hd
  rw [heigen, hV.homogeneous] at hd
  have hp := hV.positive x hx
  have hn := sq_nonneg ‖C x‖
  have hz := norm_nonneg z
  by_contra h
  have hz1 : 1 ≤ ‖z‖ := le_of_not_gt h
  have hs : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs hp.le
  nlinarith

/-- Unit-circle substitution removes the storage difference. -/
theorem storage_frequency_gain {V : E → ℝ} {A : E →ₗ[ℂ] E}
    {B : E} {C : E →ₗ[ℂ] ℂ} {D : ℂ} {μ : ℝ}
    (hV : PositiveStorage V) (hL : StrictDissipation V A B C D μ)
    (hμ : 0 ≤ μ) {z : ℂ} (hz : ‖z‖ = 1) {x : E}
    (hresponse : A x + B = z • x) : ‖C x + D‖ < μ := by
  have hd := hL x 1 (Or.inr one_ne_zero)
  simp only [one_smul, mul_one, norm_one, one_pow] at hd
  rw [hresponse, hV.homogeneous, hz] at hd
  have ho := norm_nonneg (C x + D)
  nlinarith

/-- Compactness upgrades strict pointwise gain to a strict uniform certificate. -/
theorem strict_uniform_gain {T : ℂ → ℂ} {μ : ℝ}
    (hc : ContinuousOn T (Metric.sphere (0 : ℂ) 1))
    (hb : ∀ z, ‖z‖ = 1 → ‖T z‖ < μ) :
    ∃ M : ℝ, M < μ ∧ ∀ z, ‖z‖ = 1 → ‖T z‖ ≤ M := by
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hne hc.norm
  refine ⟨‖T z‖, hb z (by simpa using hz), ?_⟩
  intro w hw
  exact hmax (by simpa using hw)

end AbstractStorage

section MatrixStorage
variable {ι : Type*} [Fintype ι]

/-- The real-valued Hermitian quadratic storage xᴴ P x. -/
def matrixStorage (P : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (dotProduct (star x) (P *ᵥ x)).re

lemma matrixStorage_homogeneous (P : Matrix ι ι ℂ) (z : ℂ) (x : ι → ℂ) :
    matrixStorage P (z • x) = ‖z‖ ^ 2 * matrixStorage P x := by
  unfold matrixStorage
  simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A concrete positive definite matrix supplies the abstract storage properties. -/
theorem positiveStorage_of_posDef {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    PositiveStorage (matrixStorage P) :=
  ⟨fun _ hx => hP.re_dotProduct_pos hx, matrixStorage_homogeneous P⟩

lemma matrixStorage_add (P Q : Matrix ι ι ℂ) (x : ι → ℂ) :
    matrixStorage (P + Q) x = matrixStorage P x + matrixStorage Q x := by
  simp [matrixStorage, add_mulVec, dotProduct_add]

lemma matrixStorage_sub (P Q : Matrix ι ι ℂ) (x : ι → ℂ) :
    matrixStorage (P - Q) x = matrixStorage P x - matrixStorage Q x := by
  simp [matrixStorage, sub_mulVec, dotProduct_sub]

lemma matrixStorage_real_smul (P : Matrix ι ι ℂ) (r : ℝ) (x : ι → ℂ) :
    matrixStorage ((r : ℂ) • P) x = r * matrixStorage P x := by
  simp [matrixStorage, smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, Complex.mul_re]

lemma matrixStorage_pullback {κ : Type*} [Fintype κ]
    (P : Matrix ι ι ℂ) (F : Matrix ι κ ℂ) (x : κ → ℂ) :
    matrixStorage (Fᴴ * P * F) x = matrixStorage P (F *ᵥ x) := by
  simp only [matrixStorage, mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    vecMul_vecMul, Matrix.mul_assoc]

/-- State-input map [A B]. -/
def storageStateMap (A : Matrix ι ι ℂ) (B : ι → ℂ) :
    Matrix ι (ι ⊕ Unit) ℂ := fun i => Sum.elim (A i) (fun _ => B i)

/-- State projection [I 0]. -/
def storageStateProjection [DecidableEq ι] : Matrix ι (ι ⊕ Unit) ℂ :=
  storageStateMap 1 0

/-- Scalar-output map [C D]. -/
def storageOutputMap (C : ι → ℂ) (D : ℂ) : Matrix Unit (ι ⊕ Unit) ℂ :=
  fun _ => Sum.elim C (fun _ => D)

/-- Input projection [0 1]. -/
def storageInputProjection : Matrix Unit (ι ⊕ Unit) ℂ :=
  storageOutputMap 0 1

/-- The strict storage LMI in coordinate-free block-matrix form. Expanding
F=[A B], E=[I 0], G=[C D], W=[0 1] gives exactly the displayed manuscript block. -/
def storageLMI [DecidableEq ι] (P A : Matrix ι ι ℂ) (B C : ι → ℂ)
    (D : ℂ) (μ : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  let F := storageStateMap A B
  let E := storageStateProjection (ι := ι)
  let G := storageOutputMap C D
  let W := storageInputProjection (ι := ι)
  Fᴴ * P * F - Eᴴ * P * E + Gᴴ * G - ((μ ^ 2 : ℝ) : ℂ) • (Wᴴ * W)

lemma storageStateMap_mulVec (A : Matrix ι ι ℂ) (B x : ι → ℂ) (w : ℂ) :
    storageStateMap A B *ᵥ Sum.elim x (fun _ : Unit => w) = A *ᵥ x + w • B := by
  ext i
  simp [storageStateMap, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

lemma storageOutputMap_mulVec (C x : ι → ℂ) (D w : ℂ) :
    storageOutputMap C D *ᵥ Sum.elim x (fun _ : Unit => w) =
      fun _ : Unit => dotProduct C x + D * w := by
  ext i
  simp [storageOutputMap, mulVec, dotProduct, Fintype.sum_sum_type]

lemma storage_unit (v : ℂ) :
    matrixStorage (1 : Matrix Unit Unit ℂ) (fun _ => v) = ‖v‖ ^ 2 := by
  simp [matrixStorage, dotProduct, Complex.star_def, Complex.conj_mul',
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

/-- Exact identity between the displayed LMI and the storage dissipation. -/
theorem storageLMI_quadratic [DecidableEq ι]
    (P A : Matrix ι ι ℂ) (B C x : ι → ℂ) (D w : ℂ) (μ : ℝ) :
    matrixStorage (storageLMI P A B C D μ) (Sum.elim x (fun _ : Unit => w)) =
      matrixStorage P (A *ᵥ x + w • B) - matrixStorage P x +
        ‖dotProduct C x + D * w‖ ^ 2 - μ ^ 2 * ‖w‖ ^ 2 := by
  simp only [storageLMI, matrixStorage_sub, matrixStorage_add, matrixStorage_real_smul]
  have hp := matrixStorage_pullback P (storageStateMap A B) (Sum.elim x (fun _ : Unit => w))
  have he := matrixStorage_pullback P (storageStateProjection (ι := ι))
    (Sum.elim x (fun _ : Unit => w))
  have hg := matrixStorage_pullback (1 : Matrix Unit Unit ℂ) (storageOutputMap C D)
    (Sum.elim x (fun _ : Unit => w))
  have hw := matrixStorage_pullback (1 : Matrix Unit Unit ℂ) (storageInputProjection (ι := ι))
    (Sum.elim x (fun _ : Unit => w))
  simp only [Matrix.mul_one] at hg hw
  rw [hp, he, hg, hw, storageStateMap_mulVec, storageOutputMap_mulVec]
  simp only [storageStateProjection, storageStateMap_mulVec, one_mulVec, Pi.zero_apply,
    smul_zero, add_zero, storageInputProjection, storageOutputMap_mulVec,
    zero_dotProduct, one_mul, zero_add, storage_unit]

/-- The scalar row as a linear map, used by strict dissipation. -/
def storageOutputLinear (C : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun := dotProduct C
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := by simp [dotProduct_smul]

/-- A negative definite concrete block LMI implies strict dissipation. -/
theorem strictDissipation_of_storageLMI [DecidableEq ι]
    {P A : Matrix ι ι ℂ} {B C : ι → ℂ} {D : ℂ} {μ : ℝ}
    (hL : (-storageLMI P A B C D μ).PosDef) :
    StrictDissipation (matrixStorage P) A.mulVecLin B (storageOutputLinear C) D μ := by
  intro x w hxw
  have hne : (Sum.elim x (fun _ : Unit => w)) ≠ 0 := by
    intro hz
    rcases hxw with hx | hw
    · apply hx
      ext i
      exact congrFun hz (Sum.inl i)
    · apply hw
      exact congrFun hz (Sum.inr ())
  have hneg := hL.re_dotProduct_pos hne
  have hh : matrixStorage (storageLMI P A B C D μ) (Sum.elim x (fun _ : Unit => w)) < 0 := by
    simpa [matrixStorage, neg_mulVec, dotProduct_neg] using hneg
  simpa [storageLMI_quadratic, storageOutputLinear] using hh

/-- The concrete LMI proves Schur stability of the entire exposed state matrix. -/
theorem storageLMI_charpoly_schur [DecidableEq ι]
    {P A : Matrix ι ι ℂ} {B C : ι → ℂ} {D : ℂ} {μ : ℝ}
    (hP : P.PosDef) (hL : (-storageLMI P A B C D μ).PosDef) :
    SchurStable A.charpoly := by
  intro z hz
  rw [charpoly_eval] at hz
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hev : A *ᵥ x = z • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
    exact (sub_eq_zero.mp he).symm
  exact storage_eigenvalue_lt_one (positiveStorage_of_posDef hP)
    (strictDissipation_of_storageLMI hL) hx hev

/-- Resolvent state and scalar transfer of the exposed state realization. -/
def matrixTransfer [DecidableEq ι] (A : Matrix ι ι ℂ) (B C : ι → ℂ)
    (D z : ℂ) : ℂ := dotProduct C ((z • 1 - A)⁻¹ *ᵥ B) + D

/-- The strict matrix LMI implies the strict gain inequality for the actual
resolvent transfer on every point of the unit circle. -/
theorem storageLMI_transfer_gain [DecidableEq ι]
    {P A : Matrix ι ι ℂ} {B C : ι → ℂ} {D : ℂ} {μ : ℝ}
    (hP : P.PosDef) (hL : (-storageLMI P A B C D μ).PosDef)
    (hμ : 0 ≤ μ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖matrixTransfer A B C D z‖ < μ := by
  have hs := storageLMI_charpoly_schur hP hL
  have hn : (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := by
    rw [← charpoly_eval]
    exact C2.GeneralBoundary.boundaryFree_of_schur hs z hz
  let x : ι → ℂ := (z • 1 - A)⁻¹ *ᵥ B
  have he : (z • (1 : Matrix ι ι ℂ) - A) *ᵥ x = B := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec]
  have hresp : A *ᵥ x + B = z • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
    rw [← he]
    abel
  exact storage_frequency_gain (positiveStorage_of_posDef hP)
    (strictDissipation_of_storageLMI hL) hμ hz hresp

/-- Stable matrices give a continuous frequency response on the unit circle. -/
theorem matrixTransfer_continuousOn [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ) (hs : SchurStable A.charpoly) :
    ContinuousOn (matrixTransfer A B C D) (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ = 1 := by simpa using hz
  have hn : (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := by
    rw [← charpoly_eval]
    exact C2.GeneralBoundary.boundaryFree_of_schur hs z hzn
  have hinv : ContinuousAt (fun z : ℂ => (z • (1 : Matrix ι ι ℂ) - A)⁻¹) z :=
    (continuousAt_matrix_inv _ (by simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hn)).comp
      ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
  have ht : ContinuousAt (matrixTransfer A B C D) z := by
    change ContinuousAt (fun z : ℂ =>
      (∑ i, C i * ∑ j, (z • (1 : Matrix ι ι ℂ) - A)⁻¹ i j * B j) + D) z
    apply ContinuousAt.add _ continuousAt_const
    apply tendsto_finset_sum Finset.univ
    intro i _
    apply continuousAt_const.mul
    apply tendsto_finset_sum Finset.univ
    intro j _
    exact ((hinv.apply_nhds i).apply_nhds j).mul_const (B j)
  exact ht.continuousWithinAt

/-- The strict LMI yields a strict uniform H∞ bound, not only pointwise ≤ μ. -/
theorem storageLMI_strict_uniform_gain [DecidableEq ι]
    {P A : Matrix ι ι ℂ} {B C : ι → ℂ} {D : ℂ} {μ : ℝ}
    (hP : P.PosDef) (hL : (-storageLMI P A B C D μ).PosDef) (hμ : 0 ≤ μ) :
    ∃ M : ℝ, M < μ ∧ ∀ z, ‖z‖ = 1 → ‖matrixTransfer A B C D z‖ ≤ M := by
  apply strict_uniform_gain (matrixTransfer_continuousOn A B C D
    (storageLMI_charpoly_schur hP hL))
  exact fun _ hz => storageLMI_transfer_gain hP hL hμ hz

/-- The concrete resolvent transfer equals the uncancelled numerator/denominator
ratio used by the phase small-gain theorem. -/
theorem matrixTransfer_eq_phase_ratio [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ) (z : ℂ) (hn : A.charpoly.eval z ≠ 0) :
    matrixTransfer A (fun i => B i ()) (C ()) (D () ()) z =
      (phaseNumerator A B C D).eval z / A.charpoly.eval z := by
  rw [charpoly_eval] at hn
  rw [phaseNumerator_eval, charpoly_eval, matrixTransfer, Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  have he : (C * (z • 1 - A).adjugate * B) () () =
      dotProduct (C ()) ((z • 1 - A).adjugate *ᵥ (fun i => B i ())) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [he]
  field_simp
  <;> ring

/-- The strict storage LMI certifies the actual retained delay-line realization
for every positive delay, via its proved characteristic polynomial. -/
theorem retainedClosure_schur_of_storage [DecidableEq ι]
    {P A : Matrix ι ι ℂ} (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ) {μ : ℝ}
    (hP : P.PosDef)
    (hL : (-storageLMI P A (fun i => B i ()) (C ()) (D () ()) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (ν : ℕ) :
    SchurStable (retainedClosure A B C D ν).charpoly := by
  have hs := storageLMI_charpoly_schur hP hL
  apply retainedClosure_schur_of_small_gain A B C D hs hμ1 _ ν
  intro z hz
  rw [← matrixTransfer_eq_phase_ratio A B C D z
    (C2.GeneralBoundary.boundaryFree_of_schur hs z hz)]
  exact (storageLMI_transfer_gain hP hL hμ0 hz).le

end MatrixStorage
end Article15
end
end CombinedSource14

/-! Source module Article15.NominalCompression -/
section CombinedSource15

/-! Exact compression of the nominal model register of one complete fast frame.
The nominal register is in negative feedback. Its external input is the actual
plant measurement; phase outputs can be any strictly proper held-plant output.
The discarded ages have zero self-dynamics and do not enter any phase output.
-/
noncomputable section
namespace Article15
namespace NominalCompression
open Matrix Polynomial
open scoped BigOperators ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `k` is the number of discarded ages; the rate ratio and nominal delay are k+1. -/
def fullA (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) :
    Matrix (n ⊕ Fin (k+1)) (n ⊕ Fin (k+1)) ℂ :=
  slowRegisterMatrix A (fun r _ => - B r) (fun j _ r => Cf j r)
    (fun j _ _ => - Df j) (k+1) (k+1)

def hatA (A : Matrix n n ℂ) (B : n → ℂ) (Cf : n → ℂ) :
    Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ :=
  retainedClosure A (fun r _ => - B r) (fun _ r => Cf r) 0 0

def fullB (B : n → ℂ) (Df : ℕ → ℂ) (k : ℕ) : n ⊕ Fin (k+1) → ℂ :=
  Sum.elim B (fun a => Df (k-a.val))

def hatB (B : n → ℂ) : n ⊕ Fin 1 → ℂ := Sum.elim B 0

def fullC (C : n → ℂ) (D : ℂ) (k : ℕ) : n ⊕ Fin (k+1) → ℂ :=
  Sum.elim C (fun a => if a.val=k then -D else 0)

def hatC (C : n → ℂ) (D : ℂ) : n ⊕ Fin 1 → ℂ := Sum.elim C (fun _ => -D)

/-- Explicit retained-age permutation, retaining exactly the last nominal age. -/
def perm (k : ℕ) : ((n ⊕ Fin 1) ⊕ UnusedAge (k+1) k 0) ≃ (n ⊕ Fin (k+1)) :=
  agePermutation n (k+1) k 0 (by omega)

/-- The discarded nominal-age block is exactly zero after one complete frame. -/
theorem unused_block_zero (k : ℕ) : unusedAgeShift (k+1) k 0 = 0 := by
  ext a b
  have ha := a.val.isLt
  simp only [Nat.mul_zero, Nat.add_zero] at ha
  have hne : a.val.val ≠ b.val.val + (k+1) := by omega
  simp [unusedAgeShift, hne]

def drive (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) :=
  unusedDrive A (fun r _ => -B r) (fun j _ r => Cf j r)
    (fun j _ _ => -Df j) (k+1) k 0

/-- The exact state decomposition is derived from all nominal register entries.
The sole hypothesis Df(0)=0 is the strictly proper phase-zero output condition. -/
theorem fullA_permuted (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0) :
    (fullA A B Cf Df k).submatrix (perm (n:=n) k) (perm (n:=n) k) =
      redundantExtension (hatA A B (Cf 0)) (drive A B Cf Df k) 0 := by
  have h := slowRegister_permuted A (fun r _ => -B r) (fun j _ r => Cf j r)
    (fun j _ _ => -Df j) (k+1) k 0 (by omega) (by omega)
  simpa [fullA, perm, hatA, drive, hD, unused_block_zero] using h

/-- Exact dimension/characteristic identity in the manuscript: k=m-1 zero modes. -/
theorem fullA_charpoly (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0) :
    (fullA A B Cf Df k).charpoly = X ^ k * (hatA A B (Cf 0)).charpoly := by
  have h := slowRegister_charpoly A (fun r _ => -B r) (fun j _ r => Cf j r)
    (fun j _ _ => -Df j) (k+1) k 0 (by omega) (by omega)
  simpa [fullA, hatA, hD] using h

/-- The exogenous actual-plant input has zero direct effect on retained theta. -/
theorem fullB_permuted (B : n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0) :
    fullB B Df k ∘ perm (n:=n) k =
      Sum.elim (hatB B) (fun a => Df (k-a.val.val)) := by
  funext a
  rcases a with (a | a) | a
  · rfl
  · have ha : a.val=0 := by omega
    simp [fullB, perm, agePermutation, ageCoordinate, activeAge, ha, hatB, hD]
  · rfl

/-- All phase outputs ignore every discarded nominal age. -/
theorem fullC_permuted (C : n → ℂ) (D : ℂ) (k : ℕ) :
    fullC C D k ∘ perm (n:=n) k = Sum.elim (hatC C D) 0 := by
  funext a
  rcases a with (a | a) | a
  · rfl
  · have ha : a.val=0 := by omega
    simp [fullC, perm, agePermutation, ageCoordinate, activeAge, ha, hatC]
  · have hne := unusedAge_val_not_last a
    simpa [fullC, perm, agePermutation, ageCoordinate] using
      (show (if a.val.val=k then -D else 0)=0 by simp_all)

/-- Transfer is invariant under any invertible relabeling of state coordinates. -/
theorem matrixTransfer_permutation {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix n n ℂ) (B C : n → ℂ) (D z : ℂ) (e : s ≃ n) :
    matrixTransfer (A.submatrix e e) (B ∘ e) (C ∘ e) D z =
      matrixTransfer A B C D z := by
  have hp : z • (1 : Matrix s s ℂ) - A.submatrix e e =
      (z • (1 : Matrix n n ℂ) - A).submatrix e e := by
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  rw [matrixTransfer, hp, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_def, Equiv.apply_symm_apply]
  rw [← Function.comp_def (C), ← Function.comp_def ((z • 1 - A)⁻¹ *ᵥ B),
    comp_equiv_dotProduct_comp_equiv]
  rfl

/-- A block which cannot feed states or outputs has no effect on transfer,
even when it is driven by the external input. -/
theorem matrixTransfer_redundant_zero {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix n n ℂ) (R : Matrix s n ℂ) (B C : n → ℂ) (Bu : s → ℂ)
    (D z : ℂ) (hz : z ≠ 0) (hA : (z • (1 : Matrix n n ℂ) - A).det ≠ 0) :
    matrixTransfer (redundantExtension A R 0) (Sum.elim B Bu) (Sum.elim C 0) D z =
      matrixTransfer A B C D z := by
  let P := z • (1 : Matrix n n ℂ) - A
  let Q := z • (1 : Matrix s s ℂ)
  have hQ : IsUnit Q := by
    apply (Matrix.isUnit_iff_isUnit_det Q).mpr
    simp [Q, Matrix.det_smul, isUnit_iff_ne_zero, hz]
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hA)
  have hpencil : z • (1 : Matrix (n ⊕ s) (n ⊕ s) ℂ) - redundantExtension A R 0 =
      Matrix.fromBlocks P 0 (-R) Q := by
    ext (i|i) (j|j) <;> simp [P, Q, redundantExtension, Matrix.one_apply]
  rw [matrixTransfer, hpencil,
    Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff P (-R) Q (iff_of_true hP hQ),
    Matrix.fromBlocks_mulVec]
  simp [matrixTransfer, P, dotProduct, Fintype.sum_sum_type]

/-- Exact full-versus-compressed transfer identity on every regular point.
No observability/minimality assumption is used. -/
theorem transfer_preserved (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : n → ℂ) (D z : ℂ) (hz : z ≠ 0)
    (hhat : (z • 1 - hatA A B (Cf 0)).det ≠ 0) :
    matrixTransfer (fullA A B Cf Df k) (fullB B Df k) (fullC C D k) D z =
      matrixTransfer (hatA A B (Cf 0)) (hatB B) (hatC C D) D z := by
  rw [← matrixTransfer_permutation _ _ _ _ _ (perm (n:=n) k), fullA_permuted A B Cf Df k hD,
    fullB_permuted B Df k hD, fullC_permuted]
  exact matrixTransfer_redundant_zero _ _ _ _ _ _ _ hz hhat

/-- Independent nominal-register semantics: the actual plant measurement w
enters as w minus the last nominal age, and each fast nominal output is shifted
into memory. This derives the full matrices from the sample-hold recursion. -/
theorem full_nominal_step (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ)
    (x : n → ℂ) (η : Fin (k+1) → ℂ) (w : ℂ) :
    fullA A B Cf Df k *ᵥ Sum.elim x η + w • fullB B Df k =
      Sum.elim
        (fun i => (A *ᵥ x) i + B i * (w - η (lastAge (k+1) (by omega))))
        (registerEvolution η
          (fun j => dotProduct (Cf j) x + Df j * (w - η (lastAge (k+1) (by omega))))
          (k+1)) := by
  rw [fullA, slowRegisterMatrix_mulVec _ _ _ _ _ _ (by omega)]
  ext r
  cases r with
  | inl i => simp [fullB, smul_eq_mul]; ring
  | inr i =>
    simp only [Pi.add_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, fullB]
    rw [registerEvolution_formula, registerEvolution_formula]
    simp only [i.isLt, dif_pos, Nat.add_sub_cancel, Matrix.mulVec, Sum.elim_inr]
    ring

/-- The compressed phase output has exactly the same w-minus-theta law. -/
theorem full_output (C x : n → ℂ) (D w : ℂ) (k : ℕ) (η : Fin (k+1) → ℂ) :
    dotProduct (fullC C D k) (Sum.elim x η) + D*w =
      dotProduct C x + D*(w - η (lastAge (k+1) (by omega))) := by
  simp only [fullC, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hs : (∑ a : Fin (k+1), (if a.val=k then -D else 0)*η a) =
      -D * η (lastAge (k+1) (by omega)) := by
    convert sum_selectLast (d:=k+1) (by omega) (-D) η using 1
    simp only [Nat.add_right_cancel_iff]
  rw [hs]
  ring

/-- Schur stability is preserved in the full nominal-memory realization. -/
theorem fullA_schur_of_hat (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (hs : SchurStable (hatA A B (Cf 0)).charpoly) :
    SchurStable (fullA A B Cf Df k).charpoly := by
  rw [fullA_charpoly A B Cf Df k hD]
  exact schur_X_pow_mul hs k

/-- A strict storage test on the retained state certifies the full exposed
nominal realization and its actual phase transfer, including discarded ages. -/
theorem storage_on_hat_certifies_full (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : n → ℂ) (D : ℂ) {P : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ} {μ : ℝ}
    (hP : P.PosDef)
    (hL : (-storageLMI P (hatA A B (Cf 0)) (hatB B) (hatC C D) D μ).PosDef)
    (hμ : 0 ≤ μ) :
    SchurStable (fullA A B Cf Df k).charpoly ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖matrixTransfer (fullA A B Cf Df k) (fullB B Df k) (fullC C D k) D z‖ < μ := by
  have hs := storageLMI_charpoly_schur hP hL
  refine ⟨fullA_schur_of_hat A B Cf Df k hD hs, ?_⟩
  intro z hz
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hn : (z • 1 - hatA A B (Cf 0)).det ≠ 0 := by
    rw [← charpoly_eval]
    exact C2.GeneralBoundary.boundaryFree_of_schur hs z hz
  rw [transfer_preserved A B Cf Df k hD C D z hzn hn]
  exact storageLMI_transfer_gain hP hL hμ hz

/-- Compactness upgrades the compressed LMI to a strict uniform bound on
the full realization, hence to the actual H-infinity norm bound. -/
theorem storage_on_hat_full_uniform_gain (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : n → ℂ) (D : ℂ) {P : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ} {μ : ℝ}
    (hP : P.PosDef)
    (hL : (-storageLMI P (hatA A B (Cf 0)) (hatB B) (hatC C D) D μ).PosDef)
    (hμ : 0 ≤ μ) :
    ∃ M : ℝ, M < μ ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖matrixTransfer (fullA A B Cf Df k) (fullB B Df k) (fullC C D k) D z‖ ≤ M := by
  have h := storage_on_hat_certifies_full A B Cf Df k hD C D hP hL hμ
  exact strict_uniform_gain (matrixTransfer_continuousOn _ _ _ _ h.1) h.2

/-- Literal supremum of the full frequency-response norm is strictly below
mu, as required by the retained alternative in the storage proposition. -/
theorem storage_on_hat_full_hInfinity (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : n → ℂ) (D : ℂ) {P : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ} {μ : ℝ}
    (hP : P.PosDef)
    (hL : (-storageLMI P (hatA A B (Cf 0)) (hatB B) (hatC C D) D μ).PosDef)
    (hμ : 0 ≤ μ) :
    sSup ((fun z : ℂ =>
      ‖matrixTransfer (fullA A B Cf Df k) (fullB B Df k) (fullC C D k) D z‖) ''
      Metric.sphere 0 1) < μ := by
  obtain ⟨M, hM, hb⟩ := storage_on_hat_full_uniform_gain A B Cf Df k hD C D hP hL hμ
  apply lt_of_le_of_lt (csSup_le ?_ ?_) hM
  · exact ⟨_, 1, by simp, rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hb z (by simpa using hz)

/-- End-to-end retained-storage certificate: all nominal ages and every actual
physical-delay age are retained in the conclusion. Storage matrices can differ
at every phase. The arbitrary register initial conditions are covered. -/
theorem storage_on_hat_certifies_all_delays (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : ℕ → n → ℂ) (D : ℕ → ℂ)
    (P : ℕ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      (-storageLMI (P j) (hatA A B (Cf 0)) (hatB B) (hatC (C j) (D j)) (D j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    SchurStable (slowRegisterMatrix (fullA A B Cf Df k)
      (fun r _ => fullB B Df k r) (fun j _ => fullC (C j) (D j) k)
      (fun j _ _ => D j) (k+1) d).charpoly := by
  have hfull := storage_on_hat_certifies_full A B Cf Df k hD (C 0) (D 0)
    (hP 0 (by omega)) (hL 0 (by omega)) hμ0
  apply full_delay_schur _ _ _ _ (k+1) (by omega) hfull.1 hμ1 _ d hd
  intro j hj z hz
  rw [← matrixTransfer_eq_phase_ratio _ _ _ _ z
    (C2.GeneralBoundary.boundaryFree_of_schur hfull.1 z hz)]
  exact ((storage_on_hat_certifies_full A B Cf Df k hD (C j) (D j)
    (hP j hj) (hL j hj) hμ0).2 z hz).le

/-- The all-delay conclusion is internal exponential stability of the entire
nominal-plus-physical memory state, not just input-output stability. -/
theorem storage_on_hat_all_delay_exponential (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : ℕ → n → ℂ) (D : ℕ → ℂ)
    (P : ℕ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      (-storageLMI (P j) (hatA A B (Cf 0)) (hatB B) (hatC (C j) (D j)) (D j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
      ∀ (x : (n ⊕ Fin (k+1)) ⊕ Fin d → ℂ) (ℓ : ℕ)
        (r : (n ⊕ Fin (k+1)) ⊕ Fin d),
        ‖((slowRegisterMatrix (fullA A B Cf Df k)
          (fun r _ => fullB B Df k r) (fun j _ => fullC (C j) (D j) k)
          (fun j _ _ => D j) (k+1) d ^ ℓ) *ᵥ x) r‖ ≤ K * q ^ ℓ * ‖x‖ :=
  state_exponential_of_charpoly_schur _
    (storage_on_hat_certifies_all_delays A B Cf Df k hD C D P hP hL hμ0 hμ1 d hd)

/-- Original fast-time decay follows for the causal finite intersample
reconstruction; the constants may depend on the selected physical delay. -/
theorem storage_on_hat_all_delay_fast_exponential (A : Matrix n n ℂ) (B : n → ℂ)
    (Cf : ℕ → n → ℂ) (Df : ℕ → ℂ) (k : ℕ) (hD : Df 0 = 0)
    (C : ℕ → n → ℂ) (D : ℕ → ℂ)
    (P : ℕ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      (-storageLMI (P j) (hatA A B (Cf 0)) (hatB B) (hatC (C j) (D j)) (D j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d)
    (R : Fin (k+1) → Matrix ((n ⊕ Fin (k+1)) ⊕ Fin d) ((n ⊕ Fin (k+1)) ⊕ Fin d) ℂ) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x : (n ⊕ Fin (k+1)) ⊕ Fin d → ℂ) (t : ℕ),
        ‖reconstructedTrajectory (by omega) R (slowRegisterMatrix (fullA A B Cf Df k)
          (fun r _ => fullB B Df k r) (fun j _ => fullC (C j) (D j) k)
          (fun j _ _ => D j) (k+1) d) x t‖ ≤ K * θ ^ t * ‖x‖ :=
  reconstructedTrajectory_exponential (by omega) R _
    (storage_on_hat_certifies_all_delays A B Cf Df k hD C D P hP hL hμ0 hμ1 d hd)

end NominalCompression
end Article15
end
end CombinedSource15

/-! Source module Article15.NominalCausal -/
section CombinedSource16

/-! Literal nominal architecture and one-frame register compression. The
external actual measurement enters the causal control as w minus nominal theta.
All state and phase coefficients are derived from the independent fast recursion.
-/
noncomputable section
namespace Article15.CausalData
open Matrix
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

/-- Convert the positive exposed register port into the nominal negative port,
without changing any zero-port plant/controller dynamics. -/
def negativeFeedback (D : CausalData g i) : CausalData g i :=
  { D with alpha := -D.alpha, Cg := -D.Cg, Cs := -D.Cs }

omit [DecidableEq g] [DecidableEq i] in
/-- Negating the exposed port is exactly negative measurement feedback;
this data transformation does not change the physical held control law. -/
theorem negative_control (D : CausalData g i) (xg : g → ℂ) (xi : i → ℂ)
    (w : Unit → ℂ) :
    D.negativeFeedback.control xg xi w = D.control xg xi (-w) := by
  simp only [negativeFeedback, control, Matrix.neg_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_add, Matrix.mulVec_sub, neg_sub, neg_add_rev, neg_neg]

omit [DecidableEq i] in
theorem negative_exposedA (D : CausalData g i) (m : ℕ) :
    D.negativeFeedback.exposedA m = D.exposedA m := by
  simp [negativeFeedback, exposedA, scheduledMonodromy, closedMonodromy]

omit [Fintype i] [DecidableEq i] in
theorem negative_exposedB (D : CausalData g i) (m : ℕ) :
    D.negativeFeedback.exposedB m = -D.exposedB m := by
  ext (z|z) u <;> simp [negativeFeedback, exposedB]

omit [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i] in
theorem negative_controlMatrix (D : CausalData g i) :
    D.negativeFeedback.controlMatrix = D.controlMatrix := by
  simp [negativeFeedback, controlMatrix]

omit [Fintype i] [DecidableEq i] in
theorem negative_phaseC (D : CausalData g i) (j : ℕ) :
    D.negativeFeedback.phaseC j = D.phaseC j := by
  simp only [phaseC, negative_controlMatrix]
  rfl

omit [Fintype i] [DecidableEq i] in
theorem negative_phaseD (D : CausalData g i) (j : ℕ) :
    D.negativeFeedback.phaseD j = -D.phaseD j := by
  simp [phaseD, phaseBeta, controlReference, negativeFeedback]

/-- The physical nominal fast matrix contains the raw model register, with a
negative measurement feedback port. Here k=m-1. -/
def originalNominalMonodromy (D : CausalData g i) (k : ℕ) :=
  D.negativeFeedback.originalMonodromy (k+1) (k+1)

def nominalFullA (D : CausalData g i) (k : ℕ) :=
  NominalCompression.fullA (D.exposedA (k+1)) (fun z => D.exposedB (k+1) z ())
    (fun j z => D.phaseC j () z) (fun j => D.phaseD j () ()) k

def nominalFullB (D : CausalData g i) (k : ℕ) :=
  NominalCompression.fullB (fun z => D.exposedB (k+1) z ()) (fun j => D.phaseD j () ()) k

def nominalFullC (D : CausalData g i) (k j : ℕ) :=
  NominalCompression.fullC (fun z => D.phaseC j () z) (D.phaseD j () ()) k

theorem nominalFullA_eq_negative_register (D : CausalData g i) (k : ℕ) :
    D.nominalFullA k = slowRegisterMatrix (D.negativeFeedback.exposedA (k+1))
      (D.negativeFeedback.exposedB (k+1)) D.negativeFeedback.phaseC
      D.negativeFeedback.phaseD (k+1) (k+1) := by
  have hC : D.negativeFeedback.phaseC = D.phaseC := funext (negative_phaseC D)
  have hD : D.negativeFeedback.phaseD = fun j => -D.phaseD j := funext (negative_phaseD D)
  rw [hC, hD, negative_exposedA, negative_exposedB]
  have hB' : (fun r (_ : Unit) => -D.exposedB (k+1) r ()) = -D.exposedB (k+1) := by
    funext r u; cases u; rfl
  have hC' : (fun j (_ : Unit) r => D.phaseC j () r) = D.phaseC := by
    funext j u r; cases u; rfl
  have hD' : (fun j (_ _ : Unit) => -D.phaseD j () ()) = fun j => -D.phaseD j := by
    funext j u v; cases u; cases v; rfl
  simp only [nominalFullA, NominalCompression.fullA, hB', hC', hD']

/-- Exact original fast architecture equals the full nominal register model,
after the same explicit plant/controller/register coordinate permutation. -/
theorem originalNominalMonodromy_eq_fullA (D : CausalData g i) (k : ℕ) :
    (D.originalNominalMonodromy k).submatrix
      (coordinatePermutation (g:=g) (i:=i) (k+1))
      (coordinatePermutation (g:=g) (i:=i) (k+1)) = D.nominalFullA k := by
  rw [originalNominalMonodromy, nominalFullA_eq_negative_register]
  exact D.negativeFeedback.augmentedMonodromy_eq_slowRegister (k+1) (k+1) (by omega)

theorem originalNominalMonodromy_charpoly (D : CausalData g i) (k : ℕ) :
    (D.originalNominalMonodromy k).charpoly = (D.nominalFullA k).charpoly := by
  rw [originalNominalMonodromy, nominalFullA_eq_negative_register]
  exact D.negativeFeedback.originalMonodromy_charpoly (k+1) (k+1) (by omega)

omit [Fintype i] [DecidableEq i] in
/-- Strict properness gives zero phase-zero feedthrough from the held input. -/
theorem nominal_phase_zero_direct (D : CausalData g i) : D.phaseD 0 = 0 := by
  simp [phaseD, phaseBeta, liftedInputMatrix]

/-- Independent nominal frame evolution, including exogenous actual measurement. -/
def nominalFrameStep (D : CausalData g i) (k : ℕ) (xg : g → ℂ) (xi : i → ℂ)
    (η : Fin (k+1) → ℂ) (w : ℂ) : ((g ⊕ i) ⊕ Fin (k+1)) → ℂ :=
  let v : Unit → ℂ := fun _ => w-η (lastAge (k+1) (by omega))
  let u := D.control xg xi v
  Sum.elim
    (Sum.elim (heldEvolution D.Ag D.Bg u xg (k+1))
      (D.AI *ᵥ xi + D.BI *ᵥ (D.alpha *ᵥ (v + D.Cg *ᵥ xg - D.Cs *ᵥ xi))))
    (registerEvolution η (fun j => (D.Cp *ᵥ heldEvolution D.Ag D.Bg u xg j) ()) (k+1))

/-- The nominal full A and B are the exact affine coefficients of the literal
sample-compute-hold recursion, not free transfer-realization parameters. -/
theorem nominal_full_state_update (D : CausalData g i) (k : ℕ)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin (k+1) → ℂ) (w : ℂ) :
    D.nominalFullA k *ᵥ Sum.elim (Sum.elim xg xi) η + w • D.nominalFullB k =
      D.nominalFrameStep k xg xi η w := by
  let v : Unit → ℂ := fun _ => w-η (lastAge (k+1) (by omega))
  have hstate := D.exposed_update (k+1) xg xi v
  have hphase := fun j => congrFun (D.phase_output j xg xi v) ()
  rw [nominalFullA, NominalCompression.fullA, slowRegisterMatrix_mulVec _ _ _ _ _ _ (by omega)]
  ext z
  cases z with
  | inl z =>
    have hz := congrFun hstate z
    simpa [nominalFrameStep, nominalFullB, NominalCompression.fullB, Matrix.mulVec,
      dotProduct, v, mul_sub, mul_add, sub_eq_add_neg, mul_comm, add_comm, add_left_comm, add_assoc] using hz
  | inr a =>
    have ha : a.val < k+1 := a.isLt
    simp only [Pi.add_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      nominalFullB, NominalCompression.fullB, nominalFrameStep]
    rw [registerEvolution_formula, registerEvolution_formula]
    simp only [dif_pos ha]
    have hp := hphase (k-a.val)
    simpa [Matrix.mulVec, dotProduct, v, mul_sub, mul_add, sub_eq_add_neg,
      mul_comm, add_comm, add_left_comm, add_assoc] using hp

/-- All phase output coefficients come from the same literal fast dynamics. -/
theorem nominal_full_phase_output (D : CausalData g i) (k j : ℕ)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin (k+1) → ℂ) (w : ℂ) :
    dotProduct (D.nominalFullC k j) (Sum.elim (Sum.elim xg xi) η) + D.phaseD j () () * w =
      (D.Cp *ᵥ heldEvolution D.Ag D.Bg
        (D.control xg xi (fun _ => w-η (lastAge (k+1) (by omega)))) xg j) () := by
  have h := congrFun (D.phase_output j xg xi
    (fun _ => w-η (lastAge (k+1) (by omega)))) ()
  have hlast : (∑ a : Fin (k+1), (if a.val=k then -D.phaseD j () () else 0) * η a) =
      -D.phaseD j () () * η (lastAge (k+1) (by omega)) := by
    have he : ∀ a : Fin (k+1), a.val=k ↔ a.val+1=k+1 := by intro a; omega
    simp only [he]
    exact sum_selectLast (by omega : 0<k+1) (-D.phaseD j () ()) η
  simp only [nominalFullC, NominalCompression.fullC, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr] at ⊢
  rw [hlast]
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_sub, mul_add, sub_eq_add_neg,
    mul_comm, add_comm, add_left_comm, add_assoc] using h

/-- The physical output row may differ from the nominal row that fills the
model register. This covers every exposed phase used by the storage LMIs. -/
theorem nominal_full_arbitrary_phase_output (D : CausalData g i)
    (Co : Matrix Unit g ℂ) (k j : ℕ)
    (xg : g → ℂ) (xi : i → ℂ) (η : Fin (k+1) → ℂ) (w : ℂ) :
    let O : CausalData g i := {D with Cp := Co}
    dotProduct (NominalCompression.fullC (fun z => O.phaseC j () z) (O.phaseD j () ()) k)
        (Sum.elim (Sum.elim xg xi) η) + O.phaseD j () () * w =
      (Co *ᵥ heldEvolution D.Ag D.Bg
        (D.control xg xi (fun _ => w-η (lastAge (k+1) (by omega)))) xg j) () := by
  exact nominal_full_phase_output {D with Cp := Co} k j xg xi η w

end Article15.CausalData
end
end CombinedSource16

/-! Source module Article15.RealizationBridges -/
section CombinedSource17

/-! Concrete semantic bridges for the real storage LMI and physical
plant-output gain change. All nominal dynamics and controller coefficients
are kept fixed by the definitions, while the actual plant output row changes. -/
noncomputable section
namespace Article15
open Matrix
open scoped ComplexOrder BigOperators

/-- Entrywise real-to-complex embedding. -/
def complexify {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map Complex.ofReal

/-- Real and imaginary state components contribute additively to the real
part of a real matrix's Hermitian quadratic form. -/
theorem complexify_quadratic_re {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (x : n → ℂ) :
    (dotProduct (star x) (complexify M *ᵥ x)).re =
      dotProduct (fun i => (x i).re) (M *ᵥ fun i => (x i).re) +
      dotProduct (fun i => (x i).im) (M *ᵥ fun i => (x i).im) := by
  simp [dotProduct, mulVec, complexify, Complex.mul_re, Complex.mul_im,
    Finset.sum_add_distrib]

/-- Positivity on all real states implies positivity on all complex states;
there is no extra complex-state LMI assumption. -/
theorem complexify_posDef {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : (complexify M).PosDef := by
  have hH : (complexify M).IsHermitian :=
    hM.1.map Complex.ofReal (by intro r; simp)
  refine ⟨hH, fun x hx => Complex.pos_iff.mpr ⟨?_, ?_⟩⟩
  · rw [complexify_quadratic_re]
    have hre := hM.posSemidef.2 (fun i => (x i).re)
    have him := hM.posSemidef.2 (fun i => (x i).im)
    simp only [star_trivial] at hre him
    by_cases hr : (fun i => (x i).re)=0
    · have hi : (fun i => (x i).im) ≠ 0 := by
        intro hi; apply hx; funext i; apply Complex.ext
        · exact congrFun hr i
        · exact congrFun hi i
      have hp := hM.2 _ hi
      simp only [star_trivial] at hp
      linarith
    · have hp := hM.2 _ hr
      simp only [star_trivial] at hp
      linarith
  · apply Eq.symm
    apply Complex.conj_eq_iff_im.mp
    change star (dotProduct (star x) (complexify M *ᵥ x)) = _
    calc
      star (dotProduct (star x) (complexify M *ᵥ x)) =
          dotProduct (star x ᵥ* complexify M) x := by
            rw [star_dotProduct, star_star, star_mulVec, hH]
      _ = dotProduct (star x) (complexify M *ᵥ x) := (dotProduct_mulVec _ _ _).symm

section RealLMI
variable {n : Type*} [Fintype n] [DecidableEq n]

def realStateMap (A : Matrix n n ℝ) (B : n → ℝ) : Matrix n (n ⊕ Unit) ℝ :=
  fun i => Sum.elim (A i) (fun _ => B i)
def realOutputMap (C : n → ℝ) (D : ℝ) : Matrix Unit (n ⊕ Unit) ℝ :=
  fun _ => Sum.elim C (fun _ => D)

def realStorageLMI (P A : Matrix n n ℝ) (B C : n → ℝ) (D μ : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  let F := realStateMap A B
  let E := realStateMap (1 : Matrix n n ℝ) 0
  let G := realOutputMap C D
  let W := realOutputMap (0 : n → ℝ) 1
  Fᵀ*P*F-Eᵀ*P*E+Gᵀ*G-μ^2 • (Wᵀ*W)

/-- Exact expansion into the four displayed blocks of the real bounded-real LMI. -/
theorem realStorageLMI_blocks
    (P A : Matrix n n ℝ) (B C : n → ℝ) (D μ : ℝ) :
    let b : Matrix n Unit ℝ := fun i _ => B i
    let c : Matrix Unit n ℝ := fun _ j => C j
    let d : Matrix Unit Unit ℝ := fun _ _ => D
    realStorageLMI P A B C D μ = Matrix.fromBlocks
      (Aᵀ*P*A-P+cᵀ*c) (Aᵀ*P*b+cᵀ*d)
      (bᵀ*P*A+dᵀ*c) (bᵀ*P*b+dᵀ*d-μ^2 • (1 : Matrix Unit Unit ℝ)) := by
  dsimp only
  ext u v
  cases u <;> cases v <;>
    simp [realStorageLMI,realStateMap,realOutputMap,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.one_apply]


lemma complexify_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    complexify (M*N)=complexify M*complexify N := Matrix.map_mul (f := Complex.ofRealHom)
lemma complexify_add {a b : Type*} (M N : Matrix a b ℝ) :
    complexify (M+N)=complexify M+complexify N := by ext i j; simp [complexify]
lemma complexify_sub {a b : Type*} (M N : Matrix a b ℝ) :
    complexify (M-N)=complexify M-complexify N := by ext i j; simp [complexify]
lemma complexify_neg {a b : Type*} (M : Matrix a b ℝ) :
    complexify (-M)=-complexify M := by ext i j; simp [complexify]
lemma complexify_smul {a b : Type*} (r : ℝ) (M : Matrix a b ℝ) :
    complexify (r • M)=(r : ℂ) • complexify M := by ext i j; simp [complexify]
lemma complexify_transpose {a b : Type*} (M : Matrix a b ℝ) :
    complexify Mᵀ=(complexify M)ᴴ := by ext i j; simp [complexify]
omit [Fintype n] in
lemma complexify_one : complexify (1 : Matrix n n ℝ)=1 := by
  ext i j; by_cases h : i=j <;> simp [complexify, Matrix.one_apply, h]
omit [Fintype n] [DecidableEq n] in
lemma complexify_stateMap (A : Matrix n n ℝ) (B : n → ℝ) :
    complexify (realStateMap A B)=storageStateMap (complexify A) (fun i => (B i : ℂ)) := by
  ext i j; cases j <;> rfl
omit [Fintype n] [DecidableEq n] in
lemma complexify_outputMap (C : n → ℝ) (D : ℝ) :
    complexify (realOutputMap C D)=storageOutputMap (fun i => (C i : ℂ)) (D : ℂ) := by
  ext i j; cases j <;> rfl

/-- The actual real symmetric block LMI embeds into exactly the Hermitian LMI
used by the resolvent proof. -/
theorem complexify_storageLMI (P A : Matrix n n ℝ) (B C : n → ℝ) (D μ : ℝ) :
    complexify (realStorageLMI P A B C D μ)=
      storageLMI (complexify P) (complexify A) (fun i => (B i : ℂ))
        (fun i => (C i : ℂ)) (D : ℂ) μ := by
  simp only [realStorageLMI, complexify_sub, complexify_add, complexify_mul,
    complexify_transpose, complexify_smul, complexify_stateMap,
    complexify_outputMap, complexify_one, Pi.zero_apply, Complex.ofReal_zero,
    Complex.ofReal_one, storageLMI, storageStateProjection, storageInputProjection]
  rfl

/-- Literal real-matrix version of the manuscript's storage test. -/
theorem real_storage_test {P A : Matrix n n ℝ} {B C : n → ℝ} {D μ : ℝ}
    (hP : P.PosDef) (hL : (-realStorageLMI P A B C D μ).PosDef) (hμ : 0 ≤ μ) :
    SchurStable (complexify A).charpoly ∧
      ∃ M : ℝ, M < μ ∧ ∀ z : ℂ, ‖z‖=1 →
        ‖matrixTransfer (complexify A) (fun i => (B i : ℂ))
          (fun i => (C i : ℂ)) (D : ℂ) z‖ ≤ M := by
  have hPC := complexify_posDef hP
  have hLC := complexify_posDef hL
  rw [complexify_neg, complexify_storageLMI] at hLC
  have hs := storageLMI_charpoly_schur hPC hLC
  exact ⟨hs, strict_uniform_gain
    (matrixTransfer_continuousOn _ _ _ _ hs)
    (fun _ hz => storageLMI_transfer_gain hPC hLC hμ hz)⟩


/-- The real strict LMI directly certifies the actual retained delay closure,
with no additional Hermitian or complex-state assumption. -/
theorem real_storage_retainedClosure_schur {P A : Matrix n n ℝ}
    (B C : n → ℝ) (D : ℝ) {μ : ℝ}
    (hP : P.PosDef) (hL : (-realStorageLMI P A B C D μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (ν : ℕ) :
    SchurStable (retainedClosure (complexify A)
      (fun (i : n) (_ : Unit) => (B i : ℂ)) (fun _ : Unit => fun i => (C i : ℂ))
      (fun _ _ : Unit => (D : ℂ)) ν).charpoly := by
  have hPC := complexify_posDef hP
  have hLC := complexify_posDef hL
  rw [complexify_neg,complexify_storageLMI] at hLC
  exact retainedClosure_schur_of_storage (P := complexify P) (A := complexify A)
    (fun (i : n) (_ : Unit) => (B i : ℂ))
    (fun _ : Unit => fun i => (C i : ℂ)) (fun _ _ : Unit => (D : ℂ))
    hPC hLC hμ0 hμ1 ν

end RealLMI

section PlantGain
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Exact held-input plant contribution at fast phase j. -/
def plantPhaseBeta (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (j : ℕ) : ℂ :=
  dotProduct Cp (∑ i ∈ Finset.range j, (Ap^i) *ᵥ Bp)

def plantPhaseC (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ)
    (plantProjection : Matrix p n ℂ) (Kx : n → ℂ) (j : ℕ) : n → ℂ :=
  (Cp ᵥ* Ap^j) ᵥ* plantProjection + plantPhaseBeta Ap Bp Cp j • Kx

def plantPhaseD (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (Kw : ℂ) (j : ℕ) : ℂ :=
  plantPhaseBeta Ap Bp Cp j*Kw

theorem plantPhaseBeta_scale (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (j : ℕ) (κ : ℂ) :
    plantPhaseBeta Ap Bp (κ • Cp) j=κ*plantPhaseBeta Ap Bp Cp j := by
  simp [plantPhaseBeta, smul_dotProduct, smul_eq_mul]

omit [Fintype n] [DecidableEq n] in
theorem plantPhaseC_scale (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ)
    (plantProjection : Matrix p n ℂ) (Kx : n → ℂ) (j : ℕ) (κ : ℂ) :
    plantPhaseC Ap Bp (κ • Cp) plantProjection Kx j=
      κ • plantPhaseC Ap Bp Cp plantProjection Kx j := by
  simp [plantPhaseC, plantPhaseBeta_scale, Matrix.smul_vecMul, smul_add, MulAction.mul_smul]

theorem plantPhaseD_scale (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (Kw : ℂ) (j : ℕ) (κ : ℂ) :
    plantPhaseD Ap Bp (κ • Cp) Kw j=κ*plantPhaseD Ap Bp Cp Kw j := by
  simp [plantPhaseD, plantPhaseBeta_scale, mul_assoc]

theorem matrixTransfer_output_scale (A : Matrix n n ℂ) (B C : n → ℂ)
    (D z κ : ℂ) : matrixTransfer A B (κ • C) (κ*D) z=κ*matrixTransfer A B C D z := by
  simp [matrixTransfer, smul_dotProduct, smul_eq_mul, mul_add]

/-- Scaling the physical strictly proper plant via Cp↦κCp gives exactly κT_j.
The held controller, fast model, exposed A/B and state projection are fixed;
only the actual plant output row is changed. -/
theorem physical_plant_gain_transfer (Ac : Matrix n n ℂ) (Bc : n → ℂ)
    (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (plantProjection : Matrix p n ℂ)
    (Kx : n → ℂ) (Kw z : ℂ) (j : ℕ) (κ : ℝ) :
    matrixTransfer Ac Bc (plantPhaseC Ap Bp ((κ:ℂ) • Cp) plantProjection Kx j)
      (plantPhaseD Ap Bp ((κ:ℂ) • Cp) Kw j) z =
      (κ:ℂ)*matrixTransfer Ac Bc (plantPhaseC Ap Bp Cp plantProjection Kx j)
        (plantPhaseD Ap Bp Cp Kw j) z := by
  rw [plantPhaseC_scale, plantPhaseD_scale, matrixTransfer_output_scale]


/-- Gain mismatch is applied to the actual phase-output construction before
forming the closure. Its stability follows from the nominal transfer bound. -/
theorem physical_plant_gain_retained_schur (Ac : Matrix n n ℂ) (Bc : n → ℂ)
    (Ap : Matrix p p ℂ) (Bp Cp : p → ℂ) (plantProjection : Matrix p n ℂ)
    (Kx : n → ℂ) (Kw : ℂ) (j : ℕ) {κ μ : ℝ}
    (hA : SchurStable Ac.charpoly) (hκ : 0 ≤ κ) (hgain : κ*μ < 1)
    (hbound : ∀z : ℂ, ‖z‖=1 →
      ‖matrixTransfer Ac Bc (plantPhaseC Ap Bp Cp plantProjection Kx j)
        (plantPhaseD Ap Bp Cp Kw j) z‖ ≤ μ) (ν : ℕ) :
    SchurStable (retainedClosure Ac (fun (i : n) (_ : Unit) => Bc i)
      (fun _ : Unit => plantPhaseC Ap Bp ((κ:ℂ) • Cp) plantProjection Kx j)
      (fun _ _ : Unit => plantPhaseD Ap Bp ((κ:ℂ) • Cp) Kw j) ν).charpoly := by
  apply retainedClosure_schur_of_small_gain _ _ _ _ hA hgain _ ν
  intro z hz
  rw [← matrixTransfer_eq_phase_ratio Ac _ _ _ z
    (C2.GeneralBoundary.boundaryFree_of_schur hA z hz)]
  rw [physical_plant_gain_transfer]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (hbound z hz) hκ

end PlantGain
end Article15
end
end CombinedSource17

/-! Source module Article15.NominalCompressionReal -/
section CombinedSource18

/-! Real retained-storage matrices certify the complete nominal and physical
memory state. The real-to-complex passage is derived entry by entry; no
complex-state positivity or coefficient-embedding hypothesis is added. -/
noncomputable section
namespace Article15.NominalCompression
open Matrix
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def realHatA (A : Matrix n n ℝ) (B Cf : n → ℝ) :
    Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks A (fun r _ => -B r) (fun _ r => Cf r) 0

def realHatB (B : n → ℝ) : n ⊕ Fin 1 → ℝ := Sum.elim B 0

def realHatC (C : n → ℝ) (D : ℝ) : n ⊕ Fin 1 → ℝ :=
  Sum.elim C (fun _ => -D)

omit [Fintype n] [DecidableEq n] in
theorem realHatA_embedding (A : Matrix n n ℝ) (B Cf : n → ℝ) :
    complexify (realHatA A B Cf) =
      hatA (complexify A) (fun r => (B r : ℂ)) (fun r => (Cf r : ℂ)) := by
  ext (i|i) (j|j) <;>
    simp [complexify, realHatA, hatA, retainedClosure, delayInput, delayOutput,
      delayShift, Matrix.mul_apply, Pi.single_apply, Fin.eq_zero]

omit [Fintype n] [DecidableEq n] in
theorem realHatB_embedding (B : n → ℝ) :
    (fun r => (realHatB B r : ℂ)) = hatB (fun r => (B r : ℂ)) := by
  funext r; cases r <;> rfl

omit [Fintype n] [DecidableEq n] in
theorem realHatC_embedding (C : n → ℝ) (D : ℝ) :
    (fun r => (realHatC C D r : ℂ)) = hatC (fun r => (C r : ℂ)) (D : ℂ) := by
  funext r; cases r <;> simp [realHatC, hatC]

/-- The retained real storage test also gives the actual full exposed
realization's Schur property and circle-supremum H-infinity bound. -/
theorem real_storage_on_hat_full_certificate
    (A : Matrix n n ℝ) (B : n → ℝ) (Cf : ℕ → n → ℝ) (Df : ℕ → ℝ)
    (k : ℕ) (hD : Df 0 = 0) (C : n → ℝ) (D : ℝ)
    {P : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ} {μ : ℝ}
    (hP : P.PosDef)
    (hL : (-realStorageLMI P (realHatA A B (Cf 0)) (realHatB B)
      (realHatC C D) D μ).PosDef) (hμ : 0 ≤ μ) :
    SchurStable (fullA (complexify A) (fun r => (B r : ℂ))
      (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k).charpoly ∧
    sSup ((fun z : ℂ => ‖matrixTransfer
      (fullA (complexify A) (fun r => (B r : ℂ))
        (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k)
      (fullB (fun r => (B r : ℂ)) (fun j => (Df j : ℂ)) k)
      (fullC (fun r => (C r : ℂ)) (D : ℂ) k) (D : ℂ) z‖) ''
      Metric.sphere 0 1) < μ := by
  have hPC := complexify_posDef hP
  have hLC := complexify_posDef hL
  rw [complexify_neg, complexify_storageLMI, realHatA_embedding,
    realHatB_embedding, realHatC_embedding] at hLC
  have hs := storage_on_hat_certifies_full (complexify A) (fun r => (B r : ℂ))
    (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k (by simp [hD])
    (fun r => (C r : ℂ)) (D : ℂ) (P := complexify P) hPC hLC hμ
  have hn := storage_on_hat_full_hInfinity (complexify A) (fun r => (B r : ℂ))
    (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k (by simp [hD])
    (fun r => (C r : ℂ)) (D : ℂ) (P := complexify P) hPC hLC hμ
  exact ⟨hs.1, hn⟩

/-- Literal real symmetric LMI on the compressed state, with the full nominal
register and every physical delay state present in the Schur conclusion. -/
theorem real_storage_on_hat_certifies_all_delays
    (A : Matrix n n ℝ) (B : n → ℝ) (Cf : ℕ → n → ℝ) (Df : ℕ → ℝ)
    (k : ℕ) (hD : Df 0 = 0) (C : ℕ → n → ℝ) (D : ℕ → ℝ)
    (P : ℕ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      (-realStorageLMI (P j) (realHatA A B (Cf 0)) (realHatB B)
        (realHatC (C j) (D j)) (D j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    SchurStable (slowRegisterMatrix
      (fullA (complexify A) (fun r => (B r : ℂ))
        (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k)
      (fun r _ => fullB (fun r => (B r : ℂ)) (fun j => (Df j : ℂ)) k r)
      (fun j _ => fullC (fun r => (C j r : ℂ)) (D j : ℂ) k)
      (fun j _ _ => (D j : ℂ)) (k+1) d).charpoly := by
  apply storage_on_hat_certifies_all_delays _ _ _ _ k
    (by simp [hD]) _ _ (fun j => complexify (P j))
    (fun j hj => complexify_posDef (hP j hj)) _ hμ0 hμ1 d hd
  intro j hj
  have h := complexify_posDef (hL j hj)
  rw [complexify_neg, complexify_storageLMI, realHatA_embedding,
    realHatB_embedding, realHatC_embedding] at h
  exact h

/-- Internal exponential decay for arbitrary initial nominal and physical
register values follows from the real retained LMI. -/
theorem real_storage_on_hat_all_delay_exponential
    (A : Matrix n n ℝ) (B : n → ℝ) (Cf : ℕ → n → ℝ) (Df : ℕ → ℝ)
    (k : ℕ) (hD : Df 0 = 0) (C : ℕ → n → ℝ) (D : ℕ → ℝ)
    (P : ℕ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      (-realStorageLMI (P j) (realHatA A B (Cf 0)) (realHatB B)
        (realHatC (C j) (D j)) (D j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
      ∀ (x : (n ⊕ Fin (k+1)) ⊕ Fin d → ℂ) (ℓ : ℕ)
        (r : (n ⊕ Fin (k+1)) ⊕ Fin d),
        ‖((slowRegisterMatrix
          (fullA (complexify A) (fun r => (B r : ℂ))
            (fun j r => (Cf j r : ℂ)) (fun j => (Df j : ℂ)) k)
          (fun r _ => fullB (fun r => (B r : ℂ)) (fun j => (Df j : ℂ)) k r)
          (fun j _ => fullC (fun r => (C j r : ℂ)) (D j : ℂ) k)
          (fun j _ _ => (D j : ℂ)) (k+1) d ^ ℓ) *ᵥ x) r‖ ≤ K * q ^ ℓ * ‖x‖ :=
  state_exponential_of_charpoly_schur _
    (real_storage_on_hat_certifies_all_delays A B Cf Df k hD C D P hP hL hμ0 hμ1 d hd)

end Article15.NominalCompression
end
end CombinedSource18

/-! Source module Article15.NominalPhysical -/
section CombinedSource19

/-! Literal two-register causal architecture: nominal and actual measured outputs
are shifted at every fast sample; the control uses the physical last age minus
the nominal last age and is held across the entire slow frame. -/
noncomputable section
namespace Article15.CausalData
open Matrix
open scoped ComplexOrder
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

def fullNominalPhysicalMatrix (D : CausalData g i) (Co : Matrix Unit g ℂ) (k d : ℕ) :=
  let O : CausalData g i := {D with Cp := Co}
  slowRegisterMatrix (D.nominalFullA k) (fun r _ => D.nominalFullB k r)
    (fun j _ => NominalCompression.fullC (O.phaseC j ()) (O.phaseD j () ()) k)
    O.phaseD (k+1) d

/-- Independent fast recursion of the complete architecture with both raw
registers. No matrix or spectral property is assumed in this definition. -/
def fullNominalPhysicalFrameStep (D : CausalData g i) (Co : Matrix Unit g ℂ)
    (k d : ℕ) (hd : 0 < d) (xg : g → ℂ) (xi : i → ℂ)
    (η : Fin (k+1) → ℂ) (ζ : Fin d → ℂ) : ((g ⊕ i) ⊕ Fin (k+1)) ⊕ Fin d → ℂ :=
  let w := ζ (lastAge d hd)
  let u := D.control xg xi (fun _ => w-η (lastAge (k+1) (by omega)))
  Sum.elim (D.nominalFrameStep k xg xi η w)
    (registerEvolution ζ (fun j => (Co *ᵥ heldEvolution D.Ag D.Bg u xg j) ()) (k+1))

/-- Exact identity with the true two-register sample-compute-hold recursion,
including every initial age of each register and distinct nominal/plant outputs. -/
theorem fullNominalPhysicalMatrix_frame (D : CausalData g i) (Co : Matrix Unit g ℂ)
    (k d : ℕ) (hd : 0 < d) (xg : g → ℂ) (xi : i → ℂ)
    (η : Fin (k+1) → ℂ) (ζ : Fin d → ℂ) :
    D.fullNominalPhysicalMatrix Co k d *ᵥ Sum.elim (Sum.elim (Sum.elim xg xi) η) ζ =
      D.fullNominalPhysicalFrameStep Co k d hd xg xi η ζ := by
  let O : CausalData g i := {D with Cp := Co}
  let w := ζ (lastAge d hd)
  have hstate := D.nominal_full_state_update k xg xi η w
  have hphase := fun j => D.nominal_full_arbitrary_phase_output Co k j xg xi η w
  rw [fullNominalPhysicalMatrix, slowRegisterMatrix_mulVec _ _ _ _ _ _ hd]
  have hS : (fun r => (D.nominalFullA k *ᵥ Sum.elim (Sum.elim xg xi) η) r +
      D.nominalFullB k r * w) = D.nominalFrameStep k xg xi η w := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hstate
  have hY : (fun j =>
      ((fun _ => NominalCompression.fullC (O.phaseC j ()) (O.phaseD j () ()) k) *ᵥ
        Sum.elim (Sum.elim xg xi) η) () + O.phaseD j () () * w) =
      fun j => (Co *ᵥ heldEvolution D.Ag D.Bg
        (D.control xg xi (fun _ => w-η (lastAge (k+1) (by omega)))) xg j) () := by
    funext j
    exact hphase j
  change Sum.elim _ (registerEvolution ζ _ (k+1)) = _
  rw [show (fun r => (D.nominalFullA k *ᵥ Sum.elim (Sum.elim xg xi) η) r +
      D.nominalFullB k r * ζ (lastAge d hd)) = _ from hS]
  change Sum.elim _ (registerEvolution ζ _ (k+1)) = _
  rw [hY]
  rfl

/-- Compressed storage certifies the literal full two-register causal frame.
The nominal row Cp and actual plant row Co need not be equal. -/
theorem fullNominalPhysical_schur_of_compressed_storage
    (D : CausalData g i) (Co : Matrix Unit g ℂ) (k : ℕ)
    (P : ℕ → Matrix ((g ⊕ i) ⊕ Fin 1) ((g ⊕ i) ⊕ Fin 1) ℂ) {μ : ℝ}
    (hP : ∀ j < k+1, (P j).PosDef)
    (hL : ∀ j < k+1,
      let O : CausalData g i := {D with Cp := Co}
      (-storageLMI (P j)
        (NominalCompression.hatA (D.exposedA (k+1)) (fun r => D.exposedB (k+1) r ())
          (D.phaseC 0 ()))
        (NominalCompression.hatB (fun r => D.exposedB (k+1) r ()))
        (NominalCompression.hatC (O.phaseC j ()) (O.phaseD j () ()))
        (O.phaseD j () ()) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    SchurStable (D.fullNominalPhysicalMatrix Co k d).charpoly := by
  let O : CausalData g i := {D with Cp := Co}
  have hD : D.phaseD 0 () () = 0 := by rw [D.nominal_phase_zero_direct]; rfl
  have h := NominalCompression.storage_on_hat_certifies_all_delays
    (D.exposedA (k+1)) (fun r => D.exposedB (k+1) r ())
    (fun j => D.phaseC j ()) (fun j => D.phaseD j () ()) k hD
    (fun j => O.phaseC j ()) (fun j => O.phaseD j () ()) P hP hL hμ0 hμ1 d hd
  have hOut : (fun j (_ _ : Unit) => O.phaseD j () ()) = O.phaseD := by
    funext j u v; cases u; cases v; rfl
  simpa only [fullNominalPhysicalMatrix, nominalFullA, nominalFullB, hOut] using h

end Article15.CausalData
end
end CombinedSource19

/-! Source module Article15.OriginalBridges -/
section CombinedSource20

/-! Real storage and actual physical gain changes, propagated to the literal
sample-compute-hold matrix with its entire original delay register. -/
noncomputable section
namespace Article15
open Matrix
open scoped ComplexOrder
namespace CausalData
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

/-- The actual plant gain is changed in its output row. Every model, controller,
and plant state/input coefficient remains fixed. -/
def withPlantGain (D : CausalData g i) (κ : ℝ) : CausalData g i :=
  {D with Cp := (κ:ℂ) • D.Cp}

omit [Fintype i] [DecidableEq i] in
@[simp] theorem gain_exposedA (D : CausalData g i) (κ : ℝ) (m : ℕ) :
    (D.withPlantGain κ).exposedA m=D.exposedA m := rfl
omit [Fintype i] [DecidableEq i] in
@[simp] theorem gain_exposedB (D : CausalData g i) (κ : ℝ) (m : ℕ) :
    (D.withPlantGain κ).exposedB m=D.exposedB m := rfl
omit [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i] in
@[simp] theorem gain_controlMatrix (D : CausalData g i) (κ : ℝ) :
    (D.withPlantGain κ).controlMatrix=D.controlMatrix := rfl
omit [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i] in
@[simp] theorem gain_controlReference (D : CausalData g i) (κ : ℝ) :
    (D.withPlantGain κ).controlReference=D.controlReference := rfl

omit [Fintype i] [DecidableEq i] in
theorem gain_phaseBase (D : CausalData g i) (κ : ℝ) (j : ℕ) :
    (D.withPlantGain κ).phaseBase j=(κ:ℂ) • D.phaseBase j := by
  unfold phaseBase withPlantGain
  rw [Matrix.smul_mul]
  ext u v
  cases v <;> simp

omit [Fintype i] [DecidableEq i] in
theorem gain_phaseBeta (D : CausalData g i) (κ : ℝ) (j : ℕ) :
    (D.withPlantGain κ).phaseBeta j=(κ:ℂ) • D.phaseBeta j := by
  unfold phaseBeta withPlantGain
  exact Matrix.smul_mul _ _ _

omit [Fintype i] [DecidableEq i] in
theorem gain_phaseC (D : CausalData g i) (κ : ℝ) (j : ℕ) :
    (D.withPlantGain κ).phaseC j=(κ:ℂ) • D.phaseC j := by
  simp [phaseC,gain_phaseBase,gain_phaseBeta,Matrix.smul_mul,smul_add]

omit [Fintype i] [DecidableEq i] in
theorem gain_phaseD (D : CausalData g i) (κ : ℝ) (j : ℕ) :
    (D.withPlantGain κ).phaseD j=(κ:ℂ) • D.phaseD j := by
  simp [phaseD,gain_phaseBeta,Matrix.smul_mul]

def phaseTransfer (D : CausalData g i) (m j : ℕ) (z : ℂ) : ℂ :=
  matrixTransfer (D.exposedA m) (fun k => D.exposedB m k ())
    (D.phaseC j ()) (D.phaseD j () ()) z

/-- Corollary gain's exact cascade identity for the same concrete architecture
whose originalMonodromy is used by the all-delay theorem. -/
theorem gain_phaseTransfer (D : CausalData g i) (κ : ℝ) (m j : ℕ) (z : ℂ) :
    (D.withPlantGain κ).phaseTransfer m j z=(κ:ℂ)*D.phaseTransfer m j z := by
  unfold phaseTransfer
  rw [gain_exposedA,gain_exposedB,gain_phaseC,gain_phaseD]
  exact matrixTransfer_output_scale _ _ _ _ _ _

/-- The physical gain mismatch certificate for the literal original Φ_d,
including every original register state and every positive finite delay. -/
theorem original_gain_schur (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) {κ μ : ℝ}
    (hκ : 0 ≤ κ) (hgain : κ*μ < 1)
    (hbound : ∀j < m, ∀z : ℂ, ‖z‖=1 → ‖D.phaseTransfer m j z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    SchurStable ((D.withPlantGain κ).originalMonodromy m d).charpoly := by
  apply (D.withPlantGain κ).original_all_delay_schur m hm (by simpa using hA) hgain _ d hd
  intro j hj z hz
  rw [← matrixTransfer_eq_phase_ratio _ _ _ _ z
    (C2.GeneralBoundary.boundaryFree_of_schur (by simpa using hA) z hz)]
  change ‖(D.withPlantGain κ).phaseTransfer m j z‖ ≤ κ*μ
  rw [gain_phaseTransfer,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (hbound j hj z hz) hκ

/-- The reciprocal interval in the manuscript, with μ>0 explicit. -/
theorem original_gain_schur_of_interval (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hgain : κ < 1/μ)
    (hbound : ∀j < m, ∀z : ℂ, ‖z‖=1 → ‖D.phaseTransfer m j z‖ ≤ μ)
    (d : ℕ) (hd : 0 < d) :
    SchurStable ((D.withPlantGain κ).originalMonodromy m d).charpoly :=
  D.original_gain_schur m hm hA hκ.le (gain_condition_of_interval hμ hgain) hbound d hd

/-- Real coordinate data for an exposed realization. The equalities express
only its coefficient embedding, and carry no positivity or stability premise. -/
structure RealExposed (D : CausalData g i) (m : ℕ) where
  A : Matrix (g ⊕ i) (g ⊕ i) ℝ
  B : (g ⊕ i) → ℝ
  C : ℕ → (g ⊕ i) → ℝ
  feedthrough : ℕ → ℝ
  A_eq : D.exposedA m=complexify A
  B_eq : ∀ k, D.exposedB m k ()=(B k : ℂ)
  C_eq : ∀j k, D.phaseC j () k=(C j k : ℂ)
  D_eq : ∀j, D.phaseD j () ()=(feedthrough j : ℂ)

/-- Literal real-matrix storage test propagated through the causal scheduling
and complete delay-register identity to the original Φ_d. -/
theorem original_real_storage_schur (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (R : D.RealExposed m) (P : ℕ → Matrix (g ⊕ i) (g ⊕ i) ℝ) {μ : ℝ}
    (hP : ∀j < m, (P j).PosDef)
    (hL : ∀j < m, (-realStorageLMI (P j) R.A R.B (R.C j) (R.feedthrough j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    SchurStable (D.originalMonodromy m d).charpoly := by
  have hs : SchurStable (D.exposedA m).charpoly := by
    rw [R.A_eq]
    exact (real_storage_test (hP 0 hm) (hL 0 hm) hμ0).1
  apply D.original_all_delay_schur m hm hs hμ1 _ d hd
  intro j hj z hz
  rw [← matrixTransfer_eq_phase_ratio _ _ _ _ z
    (C2.GeneralBoundary.boundaryFree_of_schur hs z hz)]
  obtain ⟨M,hM,hbound⟩ := (real_storage_test (hP j hj) (hL j hj) hμ0).2
  have heB : (fun k => D.exposedB m k ())=(fun k => (R.B k : ℂ)) := funext R.B_eq
  have heC : D.phaseC j ()=(fun k => (R.C j k : ℂ)) := funext (R.C_eq j)
  rw [R.A_eq,heB,heC,R.D_eq]
  exact (hbound z hz).trans hM.le

end CausalData
end Article15
end
end CombinedSource20

/-! Source module Article15.PhaseNormBridges -/
section CombinedSource21

/-! Literal finite-phase H-infinity norms and their original-architecture
certificates. These are actual suprema of the resolvent transfer on the unit
circle, not externally assumed pointwise gain bounds. -/
noncomputable section
namespace Article15.CausalData
open Set Matrix
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

/-- Actual scalar phase H-infinity norm of the stable exposed realization. -/
def phaseNorm (D : CausalData g i) (m j : ℕ) : ℝ :=
  sSup ((fun z : ℂ => ‖D.phaseTransfer m j z‖) '' Metric.sphere 0 1)

/-- The finite maximum appearing in the manuscript's all-delay certificate. -/
def maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup'
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩ (fun j => D.phaseNorm m j.val)

theorem phaseTransfer_norm_le_phaseNorm (D : CausalData g i) (m j : ℕ)
    (hA : SchurStable (D.exposedA m).charpoly) {z : ℂ} (hz : ‖z‖=1) :
    ‖D.phaseTransfer m j z‖ ≤ D.phaseNorm m j := by
  have hc : ContinuousOn (D.phaseTransfer m j) (Metric.sphere (0:ℂ) 1) :=
    matrixTransfer_continuousOn _ _ _ _ hA
  apply le_csSup ((isCompact_sphere (0:ℂ) 1).bddAbove_image hc.norm)
  exact ⟨z,by simpa using hz,rfl⟩

theorem phaseNorm_nonneg (D : CausalData g i) (m j : ℕ)
    (hA : SchurStable (D.exposedA m).charpoly) : 0 ≤ D.phaseNorm m j :=
  (norm_nonneg (D.phaseTransfer m j 1)).trans
    (D.phaseTransfer_norm_le_phaseNorm m j hA (by simp))

theorem phaseNorm_le_maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (j : ℕ) (hj : j < m) : D.phaseNorm m j ≤ D.maxPhaseNorm m hm := by
  unfold maxPhaseNorm
  exact Finset.le_sup' (s := Finset.univ) (b := (⟨j,hj⟩ : Fin m))
    (fun k : Fin m => D.phaseNorm m k.val) (Finset.mem_univ _)

theorem phaseTransfer_norm_le_maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) (j : ℕ) (hj : j < m)
    {z : ℂ} (hz : ‖z‖=1) : ‖D.phaseTransfer m j z‖ ≤ D.maxPhaseNorm m hm :=
  (D.phaseTransfer_norm_le_phaseNorm m j hA hz).trans (D.phaseNorm_le_maxPhaseNorm m hm j hj)

/-- The all-integer-delay theorem with the literal max-j H-infinity premise. -/
theorem original_all_delay_schur_of_maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) (hmax : D.maxPhaseNorm m hm < 1)
    (d : ℕ) (hd : 0 < d) : SchurStable (D.originalMonodromy m d).charpoly := by
  apply D.original_all_delay_schur m hm hA hmax _ d hd
  intro j hj z hz
  rw [← matrixTransfer_eq_phase_ratio _ _ _ _ z
    (C2.GeneralBoundary.boundaryFree_of_schur hA z hz)]
  exact D.phaseTransfer_norm_le_maxPhaseNorm m hm hA j hj hz

/-- Corollary gain in its exact reciprocal-max-H-infinity form. -/
theorem original_gain_schur_of_maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) {κ : ℝ}
    (hκ : 0 < κ) (hmax : 0 < D.maxPhaseNorm m hm)
    (hgain : κ < 1/D.maxPhaseNorm m hm) (d : ℕ) (hd : 0 < d) :
    SchurStable ((D.withPlantGain κ).originalMonodromy m d).charpoly :=
  D.original_gain_schur_of_interval m hm hA hκ hmax hgain
    (fun j hj _ hz => D.phaseTransfer_norm_le_maxPhaseNorm m hm hA j hj hz) d hd

/-- If every phase transfer has zero norm, every positive physical plant gain
is admissible. This supplies the reciprocal-bound's zero-norm edge case. -/
theorem original_gain_schur_of_zero_maxPhaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (hA : SchurStable (D.exposedA m).charpoly) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmax : D.maxPhaseNorm m hm = 0) (d : ℕ) (hd : 0 < d) :
    SchurStable ((D.withPlantGain κ).originalMonodromy m d).charpoly := by
  apply D.original_gain_schur m hm hA hκ (μ := D.maxPhaseNorm m hm) _ _ d hd
  · simp [hmax]
  · exact fun j hj _ hz => D.phaseTransfer_norm_le_maxPhaseNorm m hm hA j hj hz

/-- Compactness turns strict pointwise transfer gain into a strict supremum. -/
theorem phaseNorm_lt_of_pointwise (D : CausalData g i) (m j : ℕ)
    (hA : SchurStable (D.exposedA m).charpoly) {μ : ℝ}
    (hbound : ∀ z : ℂ, ‖z‖=1 → ‖D.phaseTransfer m j z‖ < μ) :
    D.phaseNorm m j < μ := by
  have hc : ContinuousOn (D.phaseTransfer m j) (Metric.sphere (0:ℂ) 1) :=
    matrixTransfer_continuousOn _ _ _ _ hA
  have hs := (isCompact_sphere (0:ℂ) 1).sSup_lt_iff_of_continuous
    (show (Metric.sphere (0:ℂ) 1).Nonempty from ⟨1,by simp⟩) hc.norm μ
  apply hs.mpr
  intro z hz
  exact hbound z (by simpa using hz)

/-- A finite family of strict phase bounds is a strict bound on the maximum. -/
theorem maxPhaseNorm_lt_of_phaseNorm (D : CausalData g i) (m : ℕ) (hm : 0 < m) {μ : ℝ}
    (hbound : ∀ j < m, D.phaseNorm m j < μ) : D.maxPhaseNorm m hm < μ := by
  unfold maxPhaseNorm
  apply (Finset.sup'_lt_iff _).mpr
  intro j _
  exact hbound j.val j.isLt

/-- The exact maximum-of-phase-norm conclusion of the real strict storage LMI. -/
theorem maxPhaseNorm_lt_of_real_storage (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (R : D.RealExposed m) (P : ℕ → Matrix (g ⊕ i) (g ⊕ i) ℝ) {μ : ℝ}
    (hP : ∀ j < m, (P j).PosDef)
    (hL : ∀ j < m, (-realStorageLMI (P j) R.A R.B (R.C j) (R.feedthrough j) μ).PosDef)
    (hμ : 0 ≤ μ) :
    SchurStable (D.exposedA m).charpoly ∧ D.maxPhaseNorm m hm < μ := by
  have hA : SchurStable (D.exposedA m).charpoly := by
    rw [R.A_eq]
    exact (real_storage_test (hP 0 hm) (hL 0 hm) hμ).1
  refine ⟨hA, D.maxPhaseNorm_lt_of_phaseNorm m hm ?_⟩
  intro j hj
  apply D.phaseNorm_lt_of_pointwise m j hA
  intro z hz
  obtain ⟨M,hM,hbound⟩ := (real_storage_test (hP j hj) (hL j hj) hμ).2
  have heB : (fun k => D.exposedB m k ())=(fun k => (R.B k : ℂ)) := funext R.B_eq
  have heC : D.phaseC j ()=(fun k => (R.C j k : ℂ)) := funext (R.C_eq j)
  unfold phaseTransfer
  rw [R.A_eq, heB, heC, R.D_eq]
  exact (hbound z hz).trans_lt hM

/-- All three conclusions of the full-realization strict storage proposition:
Schur exposed dynamics, strict max-phase H-infinity norm, and every physical
delay's literal original monodromy is Schur. -/
theorem original_storage_norm_certificate (D : CausalData g i) (m : ℕ) (hm : 0 < m)
    (R : D.RealExposed m) (P : ℕ → Matrix (g ⊕ i) (g ⊕ i) ℝ) {μ : ℝ}
    (hP : ∀ j < m, (P j).PosDef)
    (hL : ∀ j < m, (-realStorageLMI (P j) R.A R.B (R.C j) (R.feedthrough j) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    SchurStable (D.exposedA m).charpoly ∧ D.maxPhaseNorm m hm < μ ∧
      ∀ d : ℕ, 0 < d → SchurStable (D.originalMonodromy m d).charpoly := by
  have hc := D.maxPhaseNorm_lt_of_real_storage m hm R P hP hL hμ0
  exact ⟨hc.1, hc.2, fun d hd =>
    D.original_all_delay_schur_of_maxPhaseNorm m hm hc.1 (hc.2.trans hμ1) d hd⟩

end Article15.CausalData
end
end CombinedSource21

/-! Source module Article15.Polyphase -/
section CombinedSource22

/-! Polyphase factorization as a bilateral sequence identity and exact unitary
frequency matrices. There is no assumption of the factorization or unitarity. -/
namespace Article15
open Matrix Finset
open scoped BigOperators ComplexConjugate

/-- Which component of the older frame supplies output component `i`. -/
def phaseSource {m : ℕ} (r i : Fin m) : Fin m :=
  if h : r.val ≤ i.val then ⟨i.val - r.val, by omega⟩
  else ⟨m + i.val - r.val, by omega⟩

/-- The residue-class wiring is a permutation, not a many-to-one selector. -/
theorem phaseSource_injective {m : ℕ} (r : Fin m) :
    Function.Injective (phaseSource r) := by
  intro i j hij
  have he := congrArg Fin.val hij
  unfold phaseSource at he
  split_ifs at he <;> apply Fin.ext <;> simp only [Fin.val_mk] at he <;> omega

/-- Exact lifted sequence identity including the wrap to the preceding frame.
Indices are bilateral integers, so arbitrary prehistory is represented. -/
theorem polyphase_sequence_factorization {V : Type*} {m : ℕ} (v : ℤ → V)
    (r i : Fin m) (q ℓ : ℤ) :
    v (ℓ * m + i.val - (q * m + r.val)) =
      if r.val ≤ i.val then
        v ((ℓ - q) * m + (phaseSource r i).val)
      else v ((ℓ - q - 1) * m + (phaseSource r i).val) := by
  unfold phaseSource
  split_ifs with h
  · congr 1
    rw [Nat.cast_sub h]
    ring
  · have hr : r.val ≤ m + i.val := by omega
    congr 1
    rw [Nat.cast_sub hr, Nat.cast_add]
    ring

/-- Monomial matrix with row-dependent phase factors. -/
def phaseMonomial {m : ℕ} (r : Fin m) (w : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if phaseSource r i = j then w i else 0

/-- Orthogonality follows from the actual permutation and unit-modulus weights. -/
theorem phaseMonomial_mul_conjTranspose {m : ℕ} (r : Fin m)
    (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    phaseMonomial r w * (phaseMonomial r w).conjTranspose = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [phaseMonomial, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (phaseSource r i)]
  · by_cases hij : i = j
    · subst j
      simp [Complex.star_def, Complex.mul_conj', hw, Matrix.one_apply]
    · have hsource : phaseSource r j ≠ phaseSource r i := by
        intro h
        exact hij ((phaseSource_injective r h).symm)
      simp [hsource, hij, Matrix.one_apply]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Both sides of the unitary identity hold for the square phase matrix. -/
theorem phaseMonomial_unitary {m : ℕ} (r : Fin m)
    (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    (phaseMonomial r w).conjTranspose * phaseMonomial r w = 1 := by
  exact Matrix.mul_eq_one_comm.mp (phaseMonomial_mul_conjTranspose r w hw)

/-- Non-wrapped and wrapped zero-one selectors from Proposition 4.1. -/
def phaseL {m : ℕ} (r : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if r.val ≤ i.val ∧ phaseSource r i = j then 1 else 0

def phaseU {m : ℕ} (r : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i.val < r.val ∧ phaseSource r i = j then 1 else 0

/-- The matrix is exactly the claimed `z^q (L + z U)`, where `z` denotes
one inverse-frequency factor, i.e. `exp(-I omega)` in the manuscript. -/
theorem phase_matrix_factorization {m : ℕ} (r : Fin m) (q : ℕ) (z : ℂ) :
    phaseMonomial r (fun i => z ^ q * if r.val ≤ i.val then 1 else z) =
      z ^ q • (phaseL r + z • phaseU r) := by
  ext i j
  simp only [phaseMonomial, phaseL, phaseU, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  by_cases h : r.val ≤ i.val
  · have hn : ¬ i.val < r.val := by omega
    by_cases hs : phaseSource r i = j <;> simp [h, hn, hs]
  · have hl : i.val < r.val := by omega
    by_cases hs : phaseSource r i = j <;> simp [h, hl, hs]

/-- Exact unitary delay matrix for every point on the unit circle and any
whole-frame delay. -/
theorem polyphase_unitary {m : ℕ} (r : Fin m) (q : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    (z ^ q • (phaseL r + z • phaseU r)).conjTranspose *
      (z ^ q • (phaseL r + z • phaseU r)) = 1 := by
  rw [← phase_matrix_factorization]
  apply phaseMonomial_unitary
  intro i
  split_ifs <;> simp [norm_mul, norm_pow, hz]


open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm, not the entrywise matrix norm, is exactly one. -/
theorem polyphase_operator_norm_one {m : ℕ} (r : Fin m) (q : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z ^ q • (phaseL r + z • phaseU r)‖ = 1 := by
  letI : Nonempty (Fin m) := ⟨r⟩
  apply CStarRing.norm_of_mem_unitary
  apply Matrix.mem_unitaryGroup_iff'.mpr
  exact polyphase_unitary r q z hz

/-- Every frequency on the unit circle has the same certified gain. -/
theorem polyphase_frequency_gain {m : ℕ} (r : Fin m) (q : ℕ) :
    Set.range (fun z : {z : ℂ // ‖z‖ = 1} =>
      ‖z.val ^ q • (phaseL r + z.val • phaseU r)‖) = {1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact polyphase_operator_norm_one r q z.val z.property
  · intro hx
    have hx1 : x = 1 := hx
    subst x
    refine ⟨⟨1, norm_one⟩, ?_⟩
    exact polyphase_operator_norm_one r q 1 norm_one

/-- The frequency-domain H-infinity gain, defined as the supremum of the
Euclidean operator norms over the unit circle, is exactly one. -/
theorem polyphase_hInfinity_gain {m : ℕ} (r : Fin m) (q : ℕ) :
    sSup (Set.range (fun z : {z : ℂ // ‖z‖ = 1} =>
      ‖z.val ^ q • (phaseL r + z.val • phaseU r)‖)) = 1 := by
  rw [polyphase_frequency_gain, csSup_singleton]
end Article15
end CombinedSource22

/-! Source module Article15.RationalLoop -/
section CombinedSource23

/-! Concrete rational transfer functions for Proposition `reduced`.
Stable/proper means a rational function has a proper polynomial representation
whose denominator has all roots in the open unit disk. Frequency evaluation
uses Mathlib's canonical reduced numerator and denominator. The theorem is
proved over complex rational functions and therefore applies, in particular,
to the real-rational subclass. -/
noncomputable section
namespace Article15.RationalLoop
open Polynomial

abbrev Transfer := RatFunc ℂ
abbrev poly (p : ℂ[X]) : Transfer := algebraMap ℂ[X] Transfer p

def StableProper (f : Transfer) : Prop :=
  ∃ n p : ℂ[X], SchurStable p ∧ n.natDegree ≤ p.natDegree ∧ f=poly n/poly p

def frequencyValue (f : Transfer) (z : ℂ) : ℂ := f.num.eval z/f.denom.eval z

def delay (D : ℕ) : Transfer := (poly X)^(- (D:ℤ))

lemma schur_ne_zero {p : ℂ[X]} (hp : SchurStable p) : p ≠ 0 :=
  C2.GeneralBoundary.boundaryFree_ne_zero (C2.GeneralBoundary.boundaryFree_of_schur hp)

lemma schur_mul {p q : ℂ[X]} (hp : SchurStable p) (hq : SchurStable q) :
    SchurStable (p*q) := by
  intro z hz
  rw [eval_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

lemma stableProper_mul {f g : Transfer} (hf : StableProper f) (hg : StableProper g) :
    StableProper (f*g) := by
  obtain ⟨n,p,hp,hdeg,hf⟩ := hf
  obtain ⟨m,q,hq,hdeg',hg⟩ := hg
  refine ⟨n*m,p*q,schur_mul hp hq,?_,?_⟩
  · rw [natDegree_mul (schur_ne_zero hp) (schur_ne_zero hq)]
    exact (natDegree_mul_le).trans (Nat.add_le_add hdeg hdeg')
  · simp only [hf, hg, poly, map_mul]
    exact div_mul_div_comm _ _ _ _

/-- Canonical denominator divides every nonzero-denominator representation;
therefore evaluating a stable representation has no hidden cancellation issue. -/
theorem frequencyValue_of_representation {f : Transfer} {n p : ℂ[X]}
    (hp : p ≠ 0) (hf : f=poly n/poly p) {z : ℂ} (hpz : p.eval z ≠ 0) :
    frequencyValue f z=n.eval z/p.eval z := by
  have hdvd : f.denom ∣ p := (RatFunc.denom_dvd hp).mpr ⟨n,hf⟩
  obtain ⟨q,hq⟩ := hdvd
  have hden : f.denom.eval z ≠ 0 := by
    intro h
    apply hpz
    rw [hq, eval_mul, h, zero_mul]
  have he := congrArg (Polynomial.eval z) ((RatFunc.num_mul_eq_mul_denom_iff hp).mpr hf)
  simp only [eval_mul] at he
  unfold frequencyValue
  apply (div_eq_div_iff hden hpz).mpr
  exact he

lemma delay_eq (D : ℕ) : delay D=(poly (X^D))⁻¹ := by
  simp [delay, map_pow, zpow_neg, zpow_natCast]

/-- The actual rational inverse of 1-Hz^{-D} has numerator z^D p and the
Schur denominator z^D p-n, with equal degrees even when D=0. -/
theorem inverse_delay_stable {h : Transfer} {μ : ℝ}
    (hh : StableProper h) (hμ : μ < 1)
    (hbound : ∀z : ℂ, ‖z‖=1 → ‖frequencyValue h z‖ ≤ μ) (D : ℕ) :
    StableProper ((1-h*delay D)⁻¹) ∧ 1-h*delay D ≠ 0 := by
  obtain ⟨n,p,hp,hdegree,hrep⟩ := hh
  have hp0 := schur_ne_zero hp
  have hb : ∀z : ℂ, ‖z‖=1 → ‖n.eval z/p.eval z‖ ≤ μ := by
    intro z hz
    rw [← frequencyValue_of_representation hp0 hrep
      (C2.GeneralBoundary.boundaryFree_of_schur hp z hz)]
    exact hbound z hz
  obtain ⟨hclose,hdegreeClose⟩ := reduced_inverse_of_transfer_bound hp hdegree hμ hb D
  have hclose0 := schur_ne_zero hclose
  have hbase0 : (X^D*p : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hp0
  have hX : poly (X^D) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hP : poly p ≠ 0 := RatFunc.algebraMap_ne_zero hp0
  have hQ : poly (closurePolynomial p n D) ≠ 0 := RatFunc.algebraMap_ne_zero hclose0
  have hfactor : 1-h*delay D=poly (closurePolynomial p n D)/poly (X^D*p) := by
    rw [hrep,delay_eq]
    have hmapQ : poly (closurePolynomial p n D)=poly (X^D)*poly p-poly n := by
      simp only [poly,closurePolynomial,map_sub,map_mul]
    have hmapB : poly (X^D*p)=poly (X^D)*poly p := by simp only [poly,map_mul]
    rw [hmapQ,hmapB,sub_div,div_self (mul_ne_zero hX hP)]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hnonzero : 1-h*delay D ≠ 0 := by
    rw [hfactor]
    exact div_ne_zero hQ (RatFunc.algebraMap_ne_zero hbase0)
  refine ⟨⟨X^D*p,closurePolynomial p n D,hclose,le_of_eq hdegreeClose.symm,?_⟩,hnonzero⟩
  rw [hfactor, inv_div]

/-- A proper F cannot equal the improper function -z. Hence the nominal
factor is nonzero; no additional well-posedness premise is needed. -/
theorem nominal_nonzero {f : Transfer} (hf : StableProper f) : 1+f*delay 1 ≠ 0 := by
  obtain ⟨n,p,hp,hdeg,hrep⟩ := hf
  have hp0 := schur_ne_zero hp
  have hP : poly p ≠ 0 := RatFunc.algebraMap_ne_zero hp0
  have hX : poly X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  intro hz
  rw [hrep,delay_eq] at hz
  simp only [pow_one] at hz
  have hden := mul_ne_zero hP hX
  have hfrac : 1+poly n/poly p*(poly X)⁻¹=
      (poly p*poly X+poly n)/(poly p*poly X) := by
    rw [add_div,div_self hden]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hfrac] at hz
  have hz' : poly p*poly X+poly n=0 := (_root_.div_eq_zero_iff).mp hz |>.resolve_right hden
  have he : poly (X*p+n)=0 := by
    simp only [poly,map_add,map_mul] at hz' ⊢
    linear_combination hz'
  have he' : X*p+n=0 := (RatFunc.algebraMap_injective ℂ) (by simpa using he)
  have hn : n=-(X*p) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he')
  rw [hn,natDegree_neg,natDegree_X_mul hp0] at hdeg
  omega

/-- Concrete rational closed-loop denominator of the reduced predictor. -/
def delta (f : Transfer) (D : ℕ) : Transfer := 1+f*delay 1-f*delay D

/-- Exact rational factorization, not an assumed transfer identity. -/
theorem delta_factorization {f : Transfer} (ha : 1+f*delay 1 ≠ 0) (D : ℕ) :
    delta f D=(1+f*delay 1)*(1-(f*(1+f*delay 1)⁻¹)*delay D) := by
  unfold delta
  field_simp

/-- Proposition `reduced`, now in the concrete field of rational functions.
The hypotheses are precisely stability/properness of F and the nominal
inverse plus the strict frequency bound on H=F(1+Fz^{-1})^{-1}. -/
theorem reduced_rational_inverse {f : Transfer} {μ : ℝ}
    (hf : StableProper f)
    (ha : StableProper ((1+f*delay 1)⁻¹))
    (hμ : μ < 1)
    (hbound : ∀z : ℂ, ‖z‖=1 →
      ‖frequencyValue (f*(1+f*delay 1)⁻¹) z‖ ≤ μ) (D : ℕ) :
    StableProper ((delta f D)⁻¹) ∧ delta f D ≠ 0 ∧
      (delta f D)⁻¹=(1-(f*(1+f*delay 1)⁻¹)*delay D)⁻¹*(1+f*delay 1)⁻¹ := by
  obtain ⟨hsmall,hn⟩ := inverse_delay_stable (stableProper_mul hf ha) hμ hbound D
  have han := nominal_nonzero hf
  have hfac := delta_factorization han D
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac, mul_inv_rev]
    exact stableProper_mul hsmall ha
  · rw [hfac]
    exact mul_ne_zero han hn
  · rw [hfac, mul_inv_rev]


/-- The canonical reduced denominator inherits Schur stability from any
stable representation. -/
theorem stableProper_denom_schur {f : Transfer} (hf : StableProper f) :
    SchurStable f.denom := by
  obtain ⟨n,p,hp,_,hrep⟩ := hf
  obtain ⟨q,hq⟩ := (RatFunc.denom_dvd (schur_ne_zero hp)).mpr ⟨n,hrep⟩
  intro z hz
  apply hp z
  rw [hq,eval_mul,hz,zero_mul]

theorem frequencyValue_continuousOn {f : Transfer} (hf : StableProper f) :
    ContinuousOn (frequencyValue f) (Metric.sphere (0:ℂ) 1) := by
  apply f.num.continuous.continuousOn.div f.denom.continuous.continuousOn
  intro z hz
  exact C2.GeneralBoundary.boundaryFree_of_schur (stableProper_denom_schur hf) z
    (by simpa using hz)

/-- Actual supremum of the rational transfer modulus over the unit circle. -/
def hInfinity (f : Transfer) : ℝ :=
  sSup ((fun z => ‖frequencyValue f z‖) '' Metric.sphere (0:ℂ) 1)

theorem frequencyValue_le_hInfinity {f : Transfer} (hf : StableProper f)
    {z : ℂ} (hz : ‖z‖=1) : ‖frequencyValue f z‖ ≤ hInfinity f := by
  apply le_csSup ((isCompact_sphere (0:ℂ) 1).bddAbove_image
    (frequencyValue_continuousOn hf).norm)
  exact ⟨z,by simpa using hz,rfl⟩

/-- Supremum-norm formulation, with exactly the strict small-gain hypothesis
of the manuscript, rather than an externally supplied pointwise bound. -/
theorem reduced_rational_inverse_hInfinity {f : Transfer}
    (hf : StableProper f) (ha : StableProper ((1+f*delay 1)⁻¹))
    (hh : hInfinity (f*(1+f*delay 1)⁻¹) < 1) (D : ℕ) :
    StableProper ((delta f D)⁻¹) ∧ delta f D ≠ 0 ∧
      (delta f D)⁻¹=(1-(f*(1+f*delay 1)⁻¹)*delay D)⁻¹*(1+f*delay 1)⁻¹ :=
  reduced_rational_inverse hf ha hh
    (fun _ hz => frequencyValue_le_hInfinity (stableProper_mul hf ha) hz) D

/-- The coefficient embedding is a genuine field homomorphism, so real
rationality is preserved under the actual closed-loop arithmetic. -/
def realPolyHom : ℝ[X] →+* Transfer :=
  (algebraMap ℂ[X] Transfer).comp (Polynomial.mapRingHom Complex.ofRealHom)

lemma realPolyHom_injective : Function.Injective realPolyHom :=
  (RatFunc.algebraMap_injective ℂ).comp
    (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective)

def realEmbed : RatFunc ℝ →+* Transfer := RatFunc.liftRingHom realPolyHom
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective realPolyHom realPolyHom_injective)

lemma realEmbed_poly (p : ℝ[X]) :
    realEmbed (algebraMap ℝ[X] (RatFunc ℝ) p)=poly (p.map Complex.ofRealHom) := by
  have h := RatFunc.liftRingHom_apply_div realPolyHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective realPolyHom realPolyHom_injective) p 1
  simpa [realEmbed,realPolyHom] using h

def RealRational (f : Transfer) : Prop := ∃ g : RatFunc ℝ, realEmbed g=f

def RHInfinity (f : Transfer) : Prop := RealRational f ∧ StableProper f

def realDelay (D : ℕ) : RatFunc ℝ :=
  (algebraMap ℝ[X] (RatFunc ℝ) X)^(-(D:ℤ))

lemma realEmbed_delay (D : ℕ) : realEmbed (realDelay D)=delay D := by
  unfold realDelay delay
  rw [map_zpow₀,realEmbed_poly]
  simp

theorem reduced_inverse_real {f : Transfer} (hf : RealRational f) (D : ℕ) :
    RealRational ((delta f D)⁻¹) := by
  obtain ⟨g,rfl⟩ := hf
  refine ⟨(1+g*realDelay 1-g*realDelay D)⁻¹,?_⟩
  simp [delta,realEmbed_delay]

/-- Literal real-rational RH∞ version of Proposition `reduced`, including
stable proper inverse, nonzero Δ, and its exact rational factorization. -/
theorem reduced_RHInfinity_inverse {f : Transfer}
    (hf : RHInfinity f) (ha : RHInfinity ((1+f*delay 1)⁻¹))
    (hh : hInfinity (f*(1+f*delay 1)⁻¹) < 1) (D : ℕ) :
    RHInfinity ((delta f D)⁻¹) ∧ delta f D ≠ 0 ∧
      (delta f D)⁻¹=(1-(f*(1+f*delay 1)⁻¹)*delay D)⁻¹*(1+f*delay 1)⁻¹ := by
  obtain ⟨hs,hn,he⟩ := reduced_rational_inverse_hInfinity hf.2 ha.2 hh D
  exact ⟨⟨reduced_inverse_real hf.1 D,hs⟩,hn,he⟩

end Article15.RationalLoop
end
end CombinedSource23

/-! Source module Article15.RealArchitecture -/
section CombinedSource24

/-! Automatic coefficient embedding for the original real sampled-data
architecture. The real storage theorem below has only the manuscript's
real matrix inequalities as analytic hypotheses. -/
noncomputable section
namespace Article15
open Matrix
open scoped BigOperators ComplexOrder

lemma complexify_sum {a b ι : Type*} (s : Finset ι) (f : ι → Matrix a b ℝ) :
    complexify (∑ k ∈ s,f k)=∑ k ∈ s,complexify (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [complexify]
  | @insert k s hk ih => simp only [Finset.sum_insert hk, complexify_add, ih]

lemma complexify_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) : complexify (A^k)=(complexify A)^k := by
  induction k with
  | zero => simp [complexify_one]
  | succ k ih => rw [pow_succ,complexify_mul,ih,pow_succ]

lemma complexify_fromBlocks {a b c d : Type*}
    (A : Matrix a c ℝ) (B : Matrix a d ℝ) (C : Matrix b c ℝ) (D : Matrix b d ℝ) :
    complexify (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D) := by
  ext i j; cases i <;> cases j <;> rfl
lemma complexify_fromRows {a b c : Type*} (A : Matrix a c ℝ) (B : Matrix b c ℝ) :
    complexify (Matrix.fromRows A B)=Matrix.fromRows (complexify A) (complexify B) := by
  ext i j; cases i <;> rfl
lemma complexify_fromCols {a b c : Type*} (A : Matrix a b ℝ) (B : Matrix a c ℝ) :
    complexify (Matrix.fromCols A B)=Matrix.fromCols (complexify A) (complexify B) := by
  ext i j; cases j <;> rfl
lemma complexify_zero {a b : Type*} : complexify (0 : Matrix a b ℝ)=0 := by
  ext i j; simp [complexify]

lemma complexify_liftedInputMatrix {a b : Type*} [Fintype a] [DecidableEq a]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (m : ℕ) :
    complexify (liftedInputMatrix A B m)=liftedInputMatrix (complexify A) (complexify B) m := by
  simp only [liftedInputMatrix,complexify_sum,complexify_mul,complexify_pow]

/-- The same physical coefficient data as CausalData, over the real field. -/
structure RealCausalData (g i : Type*) where
  Ag : Matrix g g ℝ
  Bg : Matrix g Unit ℝ
  AI : Matrix i i ℝ
  BI : Matrix i Unit ℝ
  Du : Matrix Unit Unit ℝ
  alpha : Matrix Unit Unit ℝ
  Cg : Matrix Unit g ℝ
  Cu : Matrix Unit i ℝ
  Cs : Matrix Unit i ℝ
  Cp : Matrix Unit g ℝ

namespace RealCausalData
variable {g i : Type*} [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i]

def toComplex (R : RealCausalData g i) : CausalData g i where
  Ag := complexify R.Ag
  Bg := complexify R.Bg
  AI := complexify R.AI
  BI := complexify R.BI
  Du := complexify R.Du
  alpha := complexify R.alpha
  Cg := complexify R.Cg
  Cu := complexify R.Cu
  Cs := complexify R.Cs
  Cp := complexify R.Cp

def exposedA (R : RealCausalData g i) (m : ℕ) : Matrix (g ⊕ i) (g ⊕ i) ℝ :=
  scheduledMonodromy R.Ag R.Bg R.AI R.BI R.Du R.alpha R.Cg R.Cu R.Cs m

def exposedB (R : RealCausalData g i) (m : ℕ) : Matrix (g ⊕ i) Unit ℝ :=
  Matrix.fromRows (liftedInputMatrix R.Ag R.Bg m * R.Du * R.alpha) (R.BI * R.alpha)

def controlMatrix (R : RealCausalData g i) : Matrix Unit (g ⊕ i) ℝ :=
  Matrix.fromCols (R.Du*R.alpha*R.Cg) (R.Cu-R.Du*R.alpha*R.Cs)

def phaseC (R : RealCausalData g i) (j : ℕ) : Matrix Unit (g ⊕ i) ℝ :=
  Matrix.fromCols (R.Cp*R.Ag^j) 0 +
    (R.Cp*liftedInputMatrix R.Ag R.Bg j)*R.controlMatrix

def phaseD (R : RealCausalData g i) (j : ℕ) : Matrix Unit Unit ℝ :=
  (R.Cp*liftedInputMatrix R.Ag R.Bg j)*(R.Du*R.alpha)

omit [Fintype i] [DecidableEq i] in
/-- The real and complex exposed state matrices are exact coefficient images. -/
theorem exposedA_embedding (R : RealCausalData g i) (m : ℕ) :
    R.toComplex.exposedA m=complexify (R.exposedA m) := by
  simp only [CausalData.exposedA,exposedA,toComplex,scheduledMonodromy,closedMonodromy,
    complexify_fromBlocks,complexify_add,complexify_sub,complexify_mul,
    complexify_pow,complexify_liftedInputMatrix]

omit [Fintype i] [DecidableEq i] in
theorem exposedB_embedding (R : RealCausalData g i) (m : ℕ) :
    R.toComplex.exposedB m=complexify (R.exposedB m) := by
  simp only [CausalData.exposedB,exposedB,toComplex,complexify_fromRows,
    complexify_mul,complexify_liftedInputMatrix]

omit [Fintype g] [Fintype i] [DecidableEq g] [DecidableEq i] in
theorem controlMatrix_embedding (R : RealCausalData g i) :
    R.toComplex.controlMatrix=complexify R.controlMatrix := by
  simp only [CausalData.controlMatrix,controlMatrix,toComplex,complexify_fromCols,
    complexify_mul,complexify_sub]

omit [Fintype i] [DecidableEq i] in
theorem phaseC_embedding (R : RealCausalData g i) (j : ℕ) :
    R.toComplex.phaseC j=complexify (R.phaseC j) := by
  simp only [CausalData.phaseC,CausalData.phaseBase,CausalData.phaseBeta,phaseC,
    controlMatrix_embedding,complexify_fromCols,complexify_add,complexify_mul,
    complexify_pow,complexify_liftedInputMatrix,complexify_zero]
  rfl

omit [Fintype i] [DecidableEq i] in
theorem phaseD_embedding (R : RealCausalData g i) (j : ℕ) :
    R.toComplex.phaseD j=complexify (R.phaseD j) := by
  simp only [CausalData.phaseD,CausalData.phaseBeta,CausalData.controlReference,phaseD,
    complexify_mul,complexify_liftedInputMatrix]
  rfl

/-- The coefficient-embedding witness is constructed, not assumed. -/
def realExposed (R : RealCausalData g i) (m : ℕ) : R.toComplex.RealExposed m where
  A := R.exposedA m
  B := fun k => R.exposedB m k ()
  C := fun j => R.phaseC j ()
  feedthrough := fun j => R.phaseD j () ()
  A_eq := R.exposedA_embedding m
  B_eq := fun k => congrFun (congrFun (R.exposedB_embedding m) k) ()
  C_eq := fun j k => congrFun (congrFun (R.phaseC_embedding j) ()) k
  D_eq := fun j => congrFun (congrFun (R.phaseD_embedding j) ()) ()

/-- Proposition storage for the original real architecture: only real positive
matrices and the real strict LMIs are required, separately for every phase. -/
theorem original_storage_schur (R : RealCausalData g i) (m : ℕ) (hm : 0 < m)
    (P : ℕ → Matrix (g ⊕ i) (g ⊕ i) ℝ) {μ : ℝ}
    (hP : ∀j < m, (P j).PosDef)
    (hL : ∀j < m, (-realStorageLMI (P j) (R.exposedA m)
      (fun k => R.exposedB m k ()) (R.phaseC j ()) (R.phaseD j () ()) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (d : ℕ) (hd : 0 < d) :
    SchurStable (R.toComplex.originalMonodromy m d).charpoly :=
  R.toComplex.original_real_storage_schur m hm (R.realExposed m) P hP hL hμ0 hμ1 d hd


/-- All three conclusions of the manuscript's full-realization storage test,
including the literal finite maximum of true circle-supremum norms and
exponential decay of every original internal state for each finite delay. -/
theorem original_storage_full_certificate (R : RealCausalData g i)
    (m : ℕ) (hm : 0 < m) (P : ℕ → Matrix (g ⊕ i) (g ⊕ i) ℝ) {μ : ℝ}
    (hP : ∀j < m, (P j).PosDef)
    (hL : ∀j < m, (-realStorageLMI (P j) (R.exposedA m)
      (fun k => R.exposedB m k ()) (R.phaseC j ()) (R.phaseD j () ()) μ).PosDef)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    SchurStable (R.toComplex.exposedA m).charpoly ∧
      R.toComplex.maxPhaseNorm m hm < μ ∧
      ∀d : ℕ, 0 < d → ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
        ∀ (x : (g ⊕ Fin d) ⊕ i → ℂ) (ℓ : ℕ) (k : (g ⊕ Fin d) ⊕ i),
          ‖(((R.toComplex.originalMonodromy m d)^ℓ)*ᵥx) k‖ ≤ K*q^ℓ*‖x‖ := by
  have hc := R.toComplex.original_storage_norm_certificate m hm
    (R.realExposed m) P hP hL hμ0 hμ1
  exact ⟨hc.1,hc.2.1,fun d hd => state_exponential_of_charpoly_schur _ (hc.2.2 d hd)⟩

end RealCausalData
end Article15
end
end CombinedSource24

/-! Source module Article15.ScalarGain -/
section CombinedSource25

/-!
# Exact scalar gain threshold (Article 15, Proposition `prop:astar`)

This module fixes the positive-gain domain explicitly. The proof of the real
frequency condition uses rational interval splitting and a Bernstein identity,
rather than invoking an unformalized Sturm computation.
-/

namespace Article15.ScalarGain

noncomputable section

/-- Quartic whose relevant root is the exact scalar threshold. -/
def thresholdPoly (a : ℝ) : ℝ := 49*a^4 + 32*a^3 - 544*a^2 - 512*a + 256

/-- Leading coefficient of the quadratic frequency gap. -/
def gapA (a : ℝ) : ℝ := 6*a^2 + 8*a
/-- Linear coefficient of the quadratic frequency gap. -/
def gapB (a : ℝ) : ℝ := 13*a^2 - 16
/-- Constant coefficient of the quadratic frequency gap. -/
def gapC (a : ℝ) : ℝ := 5*a^2 - 8*a + 16
/-- Eight times the squared-modulus gap on the unit circle. -/
def frequencyGap (a x : ℝ) : ℝ := gapA a*x^2 + gapB a*x + gapC a

lemma gapA_pos {a : ℝ} (ha : 0 < a) : 0 < gapA a := by
  unfold gapA
  positivity

lemma frequencyGap_one (a : ℝ) : frequencyGap a 1 = 24*a^2 := by
  unfold frequencyGap gapA gapB gapC
  ring

lemma frequencyGap_neg_one (a : ℝ) : frequencyGap a (-1) = 2*(16-a^2) := by
  unfold frequencyGap gapA gapB gapC
  ring

lemma frequencyGap_square_identity (a x : ℝ) :
    4*gapA a*frequencyGap a x = (2*gapA a*x+gapB a)^2-thresholdPoly a := by
  unfold frequencyGap gapA gapB gapC thresholdPoly
  ring

lemma thresholdPoly_shift (a : ℝ) :
    thresholdPoly a = 49*(a-3)^4+620*(a-3)^3+2390*(a-3)^2+2380*(a-3)-1343 := by
  unfold thresholdPoly
  ring

lemma thresholdPoly_strictMono : StrictMonoOn thresholdPoly (Set.Ici 3) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [thresholdPoly_shift a, thresholdPoly_shift b]
  have h0 : 0 ≤ a-3 := by linarith
  have h1 : a-3 < b-3 := by linarith
  have h2 : (a-3)^2 ≤ (b-3)^2 := by gcongr
  have h3 : (a-3)^3 ≤ (b-3)^3 := by gcongr
  have h4 : (a-3)^4 ≤ (b-3)^4 := by gcongr
  linarith

lemma thresholdPoly_continuous : Continuous thresholdPoly := by
  unfold thresholdPoly
  fun_prop

lemma thresholdPoly_three : thresholdPoly 3 = -1343 := by norm_num [thresholdPoly]
lemma thresholdPoly_four : thresholdPoly 4 = 4096 := by norm_num [thresholdPoly]

/-- Existence and uniqueness of the relevant quartic root, with no numeric oracle. -/
theorem exists_unique_threshold : ∃! a : ℝ, a ∈ Set.Ioo 3 4 ∧ thresholdPoly a = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (thresholdPoly 3) (thresholdPoly 4) := by
    rw [thresholdPoly_three, thresholdPoly_four]
    constructor <;> norm_num
  obtain ⟨a, ha, hqa⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4)
    thresholdPoly_continuous.continuousOn hmem
  have ha3 : 3 < a := by
    have hn : a ≠ 3 := by intro h; subst a; norm_num [thresholdPoly] at hqa
    exact lt_of_le_of_ne ha.1 (Ne.symm hn)
  have ha4 : a < 4 := by
    have hn : a ≠ 4 := by intro h; subst a; norm_num [thresholdPoly] at hqa
    exact lt_of_le_of_ne ha.2 hn
  refine ⟨a, ⟨⟨ha3, ha4⟩, hqa⟩, ?_⟩
  intro b hb
  exact thresholdPoly_strictMono.injOn (le_of_lt hb.1.1) (le_of_lt ha3)
    (hb.2.trans hqa.symm)

/-- The exactly specified root in `(3,4)`. -/
def gainThreshold : ℝ := Classical.choose exists_unique_threshold.exists

lemma gainThreshold_spec : gainThreshold ∈ Set.Ioo 3 4 ∧ thresholdPoly gainThreshold = 0 :=
  Classical.choose_spec exists_unique_threshold.exists

lemma gainThreshold_gt_three : 3 < gainThreshold := gainThreshold_spec.1.1
lemma gainThreshold_lt_four : gainThreshold < 4 := gainThreshold_spec.1.2
lemma thresholdPoly_gainThreshold : thresholdPoly gainThreshold = 0 := gainThreshold_spec.2

lemma thresholdPoly_neg_iff {a : ℝ} (ha : 3 ≤ a) :
    thresholdPoly a < 0 ↔ a < gainThreshold := by
  constructor
  · intro hneg
    by_contra hnot
    have hle : gainThreshold ≤ a := le_of_not_gt hnot
    have hm := thresholdPoly_strictMono.monotoneOn
      (le_of_lt gainThreshold_gt_three) ha hle
    rw [thresholdPoly_gainThreshold] at hm
    linarith
  · intro hlt
    have hm := thresholdPoly_strictMono ha (le_of_lt gainThreshold_gt_three) hlt
    simpa only [thresholdPoly_gainThreshold] using hm

/-- Bernstein form on the rational interval `[1/2,3]`. -/
lemma thresholdPoly_bernstein (a : ℝ) :
    let t := (2*a-1)/5
    16*thresholdPoly a =
      -2063*(1-t)^4 - 48552*t*(1-t)^3 - 175528*t^2*(1-t)^2 -
      181152*t^3*(1-t) - 21488*t^4 := by
  dsimp
  unfold thresholdPoly
  ring

lemma thresholdPoly_neg_middle {a : ℝ} (ha : (1:ℝ)/2 ≤ a) (hb : a ≤ 3) :
    thresholdPoly a < 0 := by
  let t := (2*a-1)/5
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h1 : 0 ≤ 1-t := by linarith
  have h2 : 0 ≤ t*(1-t)^3 := by positivity
  have h3 : 0 ≤ t^2*(1-t)^2 := by positivity
  have h4 : 0 ≤ t^3*(1-t) := by positivity
  have h5 : 0 ≤ t^4 := by positivity
  have h6 : 0 ≤ (1-t)^4 := by positivity
  have hid : 16*thresholdPoly a =
      -2063*(1-t)^4 - 48552*t*(1-t)^3 - 175528*t^2*(1-t)^2 -
      181152*t^3*(1-t) - 21488*t^4 := thresholdPoly_bernstein a
  rcases lt_or_eq_of_le ht1 with ht | ht
  · have hp : 0 < (1-t)^4 := pow_pos (by linarith) _
    nlinarith only [hid, h2, h3, h4, h5, hp]
  · have hp : 0 < t^4 := by rw [ht]; norm_num
    nlinarith only [hid, h2, h3, h4, h6, hp]

lemma frequencyGap_pos_of_quartic_neg {a : ℝ} (ha : 0 < a)
    (hq : thresholdPoly a < 0) (x : ℝ) : 0 < frequencyGap a x := by
  have hA := gapA_pos ha
  have hid := frequencyGap_square_identity a x
  have hs := sq_nonneg (2*gapA a*x+gapB a)
  nlinarith only [hA, hid, hs, hq]

/-- Small gains are handled directly at the endpoint, avoiding the irrelevant quartic root. -/
lemma frequencyGap_pos_small {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ (1:ℝ)/2)
    (hx : x ∈ Set.Icc (-1) 1) : 0 < frequencyGap a x := by
  have hA := gapA_pos ha
  have haSq : a^2 ≤ 1/4 := by nlinarith
  have hder : 2*gapA a+gapB a < 0 := by
    unfold gapA gapB
    nlinarith
  have hbr : gapA a*(x+1)+gapB a < 0 := by
    nlinarith only [hA, hder, hx.2]
  have hid : frequencyGap a x - frequencyGap a 1 =
      (x-1)*(gapA a*(x+1)+gapB a) := by
    unfold frequencyGap
    ring
  have hp : 0 ≤ (x-1)*(gapA a*(x+1)+gapB a) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (le_of_lt hbr)
  rw [frequencyGap_one] at hid
  have hs : 0 < a^2 := sq_pos_of_pos ha
  nlinarith only [hid, hp, hs]

/-- Location of the quadratic's minimizing vertex in the relevant gain range. -/
lemma frequencyGap_vertex_mem {a : ℝ} (ha : 3 ≤ a) (ha4 : a < 4) :
    -gapB a/(2*gapA a) ∈ Set.Icc (-1) 1 := by
  have hp : 0 < a := by linarith
  have hA : 0 < 2*gapA a := by have := gapA_pos hp; linarith
  have hs0 : 0 ≤ a^2 := sq_nonneg a
  have hs4 : a^2 < 16 := by nlinarith
  have hb : 0 < gapB a := by unfold gapB; nlinarith
  constructor
  · apply (le_div_iff₀ hA).2
    unfold gapA gapB
    nlinarith
  · apply (div_le_iff₀ hA).2
    nlinarith only [hb, hA]

lemma frequencyGap_vertex_identity {a : ℝ} (ha : 0 < a) :
    4*gapA a*frequencyGap a (-gapB a/(2*gapA a)) = -thresholdPoly a := by
  rw [frequencyGap_square_identity]
  have hA : 2*gapA a ≠ 0 := by have := gapA_pos ha; positivity
  have hz : 2*gapA a*(-gapB a/(2*gapA a))+gapB a = 0 := by
    field_simp [ne_of_gt (gapA_pos ha)] <;> ring
  rw [hz]
  ring

/-- Exact real-frequency criterion for every strictly positive gain. -/
theorem frequencyGap_positive_iff {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Set.Icc (-1:ℝ) 1, 0 < frequencyGap a x) ↔ a < gainThreshold := by
  constructor
  · intro hall
    have hend := hall (-1) (by constructor <;> norm_num)
    rw [frequencyGap_neg_one] at hend
    have ha4 : a < 4 := by nlinarith
    by_cases ha3 : a < 3
    · exact lt_trans ha3 gainThreshold_gt_three
    · have h3 : 3 ≤ a := le_of_not_gt ha3
      have hv := hall (-gapB a/(2*gapA a)) (frequencyGap_vertex_mem h3 ha4)
      have hid := frequencyGap_vertex_identity ha
      have hA := gapA_pos ha
      have hmul : 0 < 4*gapA a*frequencyGap a (-gapB a/(2*gapA a)) := by positivity
      have hq : thresholdPoly a < 0 := by linarith
      exact (thresholdPoly_neg_iff h3).1 hq
  · intro haStar x hx
    by_cases ha2 : a ≤ (1:ℝ)/2
    · exact frequencyGap_pos_small ha ha2 hx
    · by_cases ha3 : a ≤ 3
      · exact frequencyGap_pos_of_quartic_neg ha
          (thresholdPoly_neg_middle (le_of_lt (lt_of_not_ge ha2)) ha3) x
      · exact frequencyGap_pos_of_quartic_neg ha
          ((thresholdPoly_neg_iff (le_of_lt (lt_of_not_ge ha3))).2 haStar) x


/-- Quadratic denominator of the actual reduced transfer, without normalization. -/
def scalarDenominator (a : ℝ) (z : ℂ) : ℂ :=
  ((1+3*a/4 : ℝ) : ℂ)*z^2 + ((a-1 : ℝ) : ℂ)*z + ((a/4 : ℝ) : ℂ)

/-- Numerator of the actual reduced transfer. -/
def scalarNumerator (a : ℝ) (z : ℂ) : ℂ := ((a/4 : ℝ) : ℂ)*z*(3*z+1)

/-- Actual rational reduced-loop transfer evaluated at a complex frequency. -/
def scalarTransfer (a : ℝ) (z : ℂ) : ℂ := scalarNumerator a z / scalarDenominator a z

lemma scalarDenominator_re (a : ℝ) (z : ℂ) :
    (scalarDenominator a z).re = (1+3*a/4)*(z.re^2-z.im^2)+(a-1)*z.re+a/4 := by
  simp [scalarDenominator, pow_two, Complex.mul_re, Complex.mul_im]

lemma scalarDenominator_im (a : ℝ) (z : ℂ) :
    (scalarDenominator a z).im = 2*(1+3*a/4)*z.re*z.im+(a-1)*z.im := by
  simp [scalarDenominator, pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Every root of the true transfer denominator is strictly inside the unit disk. -/
theorem scalarDenominator_schur {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : scalarDenominator a z = 0) : ‖z‖ < 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  rw [scalarDenominator_re] at hre
  rw [scalarDenominator_im] at him
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  have hA : 0 < 1+3*a/4 := by linarith
  by_cases hy : z.im = 0
  · rw [hy] at hre
    have hxlo : -1 < z.re := by
      by_contra h
      have hx : z.re ≤ -1 := le_of_not_gt h
      have hf : (1+3*a/4)*(z.re-1)+(a-1) < 0 := by nlinarith
      have hm : 0 ≤ (z.re+1)*((1+3*a/4)*(z.re-1)+(a-1)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hf)
      nlinarith [hm]
    have hxhi : z.re < 1 := by
      by_contra h
      have hx : 1 ≤ z.re := le_of_not_gt h
      have hf : 0 < (1+3*a/4)*(z.re+1)+(a-1) := by nlinarith
      have hm : 0 ≤ (z.re-1)*((1+3*a/4)*(z.re+1)+(a-1)) :=
        mul_nonneg (by linarith) (le_of_lt hf)
      nlinarith [hm]
    have hn : ‖z‖^2 = z.re^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hy]
      ring
    have hprod : 0 < (z.re+1)*(1-z.re) := mul_pos (by linarith) (by linarith)
    nlinarith [norm_nonneg z]
  · have hl : 2*(1+3*a/4)*z.re+(a-1) = 0 := by
      have hm : z.im*(2*(1+3*a/4)*z.re+(a-1)) = 0 := by nlinarith [him]
      exact (mul_eq_zero.mp hm).resolve_left hy
    have hn : (1+3*a/4)*(z.re^2+z.im^2) = a/4 := by
      linear_combination z.re * hl - hre
    have hnorm : ‖z‖^2 = z.re^2+z.im^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← hnorm] at hn
    by_contra h
    have hn1 : 1 ≤ ‖z‖ := le_of_not_gt h
    have hsq : 1 ≤ ‖z‖^2 := by nlinarith [norm_nonneg z]
    have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hA)
    nlinarith only [hm, hn, ha]

lemma scalarDenominator_ne_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = 1) :
    scalarDenominator a z ≠ 0 := by
  intro h
  have hs := scalarDenominator_schur ha h
  rw [hz] at hs
  exact (lt_irrefl (1:ℝ)) hs

lemma unit_normSq {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma unit_coordinate_identity {z : ℂ} (hz : ‖z‖ = 1) : z.re^2+z.im^2 = 1 := by
  have h := unit_normSq hz
  simpa only [Complex.normSq_apply, pow_two] using h

lemma scalarDenominator_normSq (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (scalarDenominator a z) =
      ((1+a)*z.re+(a-1))^2+(1+a/2)^2*z.im^2 := by
  have hs := unit_normSq hz
  have hc : z * star z = 1 := by
    simpa [hz] using Complex.mul_conj' z
  have hid : scalarDenominator a z * star z =
      ((1+3*a/4 : ℝ):ℂ)*z + ((a-1:ℝ):ℂ) + ((a/4:ℝ):ℂ)*star z := by
    unfold scalarDenominator
    calc
      _ = ((1+3*a/4 : ℝ):ℂ)*z*(z*star z) +
          ((a-1:ℝ):ℂ)*(z*star z) + ((a/4:ℝ):ℂ)*star z := by ring
      _ = _ := by rw [hc]; ring
  have hnorm : Complex.normSq (scalarDenominator a z * star z) =
      Complex.normSq (scalarDenominator a z) := by
    rw [Complex.normSq_mul]
    simp only [Complex.star_def, Complex.normSq_conj, hs, mul_one]
  rw [← hnorm, hid]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def]
  ring

lemma scalarNumerator_normSq (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (scalarNumerator a z) = a^2*(10+6*z.re)/16 := by
  have hc := unit_coordinate_identity hz
  have hs := unit_normSq hz
  unfold scalarNumerator
  rw [Complex.normSq_mul, Complex.normSq_mul, hs]
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  linear_combination (9*a^2/16)*hc

/-- Exact link between the manuscript polynomial and the actual complex transfer. -/
theorem modulus_gap_identity (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (scalarDenominator a z)-Complex.normSq (scalarNumerator a z) =
      frequencyGap a z.re/8 := by
  rw [scalarDenominator_normSq a hz, scalarNumerator_normSq a hz]
  have hc := unit_coordinate_identity hz
  unfold frequencyGap gapA gapB gapC
  linear_combination (1+a/2)^2*hc


lemma scalarTransfer_norm_lt_one_iff {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖scalarTransfer a z‖ < 1 ↔ 0 < frequencyGap a z.re := by
  have hd : 0 < ‖scalarDenominator a z‖ := norm_pos_iff.mpr (scalarDenominator_ne_zero ha hz)
  rw [scalarTransfer, norm_div, div_lt_one hd]
  have hid := modulus_gap_identity a hz
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hid
  constructor
  · intro h
    have hprod : 0 < (‖scalarDenominator a z‖-‖scalarNumerator a z‖)*
        (‖scalarDenominator a z‖+‖scalarNumerator a z‖) :=
      mul_pos (by linarith) (by linarith [norm_nonneg (scalarNumerator a z)])
    nlinarith only [hid, hprod]
  · intro h
    nlinarith only [hid, h, hd, norm_nonneg (scalarNumerator a z)]

lemma unit_real_part_mem {z : ℂ} (hz : ‖z‖ = 1) : z.re ∈ Set.Icc (-1:ℝ) 1 := by
  have h := Complex.abs_re_le_norm z
  rw [hz] at h
  exact abs_le.mp h

/-- Every point of `[-1,1]` is the real part of an actual unit-circle point. -/
lemma exists_unit_with_real_part {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = x := by
  have hnonneg : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  let z : ℂ := ⟨x, Real.sqrt (1-x^2)⟩
  have hs : ‖z‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change x*x + Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1
    nlinarith only [Real.sq_sqrt hnonneg]
  refine ⟨z, ?_, rfl⟩
  nlinarith [norm_nonneg z]

/-- The exact scalar gain equivalence at all genuine complex frequencies. -/
theorem scalarTransfer_pointwise_lt_one_iff {a : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, ‖z‖ = 1 → ‖scalarTransfer a z‖ < 1) ↔ a < gainThreshold := by
  rw [← frequencyGap_positive_iff ha]
  constructor
  · intro hall x hx
    obtain ⟨z, hz, hzx⟩ := exists_unit_with_real_part hx
    have h := (scalarTransfer_norm_lt_one_iff ha hz).1 (hall z hz)
    simpa only [hzx] using h
  · intro hall z hz
    exact (scalarTransfer_norm_lt_one_iff ha hz).2 (hall z.re (unit_real_part_mem hz))

lemma scalarTransfer_continuousOn_unit {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun z : ℂ => ‖scalarTransfer a z‖) (Metric.sphere 0 1) := by
  have hn : Continuous (scalarNumerator a) := by unfold scalarNumerator; fun_prop
  have hd : Continuous (scalarDenominator a) := by unfold scalarDenominator; fun_prop
  have hquot : ContinuousOn (scalarTransfer a) (Metric.sphere 0 1) :=
    hn.continuousOn.div hd.continuousOn
      (fun z hz => scalarDenominator_ne_zero ha (mem_sphere_zero_iff_norm.mp hz))
  exact hquot.norm

/-- Boundary supremum norm of the proper stable rational scalar transfer.
`scalarDenominator_schur` supplies genuine stability for every positive `a`. -/
def scalarHInfinity (a : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖scalarTransfer a z‖) '' Metric.sphere 0 1)

/-- Full exact small-gain threshold for the actual stable rational transfer.
The positive-gain hypothesis is essential to the manuscript's specified family. -/
theorem scalarHInfinity_lt_one_iff {a : ℝ} (ha : 0 < a) :
    scalarHInfinity a < 1 ↔ a < gainThreshold := by
  have hne : (Metric.sphere (0:ℂ) 1).Nonempty := by
    exact ⟨1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
  have hc := (isCompact_sphere (0:ℂ) 1).sSup_lt_iff_of_continuous hne
    (scalarTransfer_continuousOn_unit ha) (1:ℝ)
  have heq : scalarHInfinity a < 1 ↔
      ∀ z : ℂ, ‖z‖ = 1 → ‖scalarTransfer a z‖ < 1 := by
    simpa only [scalarHInfinity, mem_sphere_zero_iff_norm] using hc
  exact heq.trans (scalarTransfer_pointwise_lt_one_iff ha)

/-- Exact rational isolation supporting the decimal value reported in the manuscript. -/
theorem gainThreshold_decimal_bracket :
    (3392939655016705:ℝ)/1000000000000000 < gainThreshold ∧
    gainThreshold < (339293965501671:ℝ)/100000000000000 := by
  constructor
  · apply (thresholdPoly_neg_iff (by norm_num)).1
    norm_num [thresholdPoly]
  · have hhi : 0 < thresholdPoly ((339293965501671:ℝ)/100000000000000) := by
      norm_num [thresholdPoly]
    by_contra h
    have hm := thresholdPoly_strictMono.monotoneOn
      (by norm_num : 3 ≤ (339293965501671:ℝ)/100000000000000)
      (le_of_lt gainThreshold_gt_three) (le_of_not_gt h)
    rw [thresholdPoly_gainThreshold] at hm
    linarith

end
end Article15.ScalarGain
end CombinedSource25

/-! Source module Article15 -/
section CombinedSource26

end CombinedSource26

/-! Source module Joint.BackwardEuler -/
section CombinedSource27

/-! The exact Schur threshold for proportional feedback around the backward-Euler integrator chain. -/

noncomputable section

open Polynomial Real
open C2.NGamma.PolynomialModel (SchurStable)

namespace Joint.BackwardEuler

/-- Characteristic polynomial of the order-`n` proportional backward-Euler loop. -/
def characteristic (n : ℕ) (α : ℝ) : Polynomial ℂ :=
  (X - 1) ^ n + C (α : ℂ) * X ^ n

private theorem eval_characteristic (n : ℕ) (α : ℝ) (z : ℂ) :
    (characteristic n α).eval z = (z - 1) ^ n + (α : ℂ) * z ^ n := by
  simp [characteristic]

private theorem polar_power (ρ θ : ℝ) (n : ℕ) :
    ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
      ((ρ ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  push_cast
  ring_nf

private theorem polar_re (ρ θ : ℝ) :
    ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = ρ * Real.cos θ := by
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]

/-- Every solution of `u^n = -ρ^n` has the same radius and real part at most
`ρ cos(π/n)`, including negative principal arguments. -/
theorem root_geometry {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    {u : ℂ} (hu : u ^ n = -((ρ ^ n : ℝ) : ℂ)) :
    ‖u‖ = ρ ∧ u.re ≤ ρ * Real.cos (π / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : ‖u‖ = ρ := by
    apply (pow_left_inj₀ (norm_nonneg _) hρ.le hn.ne').mp
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      using congrArg (fun z : ℂ => ‖z‖) hu
  have hpower := polar_power ρ u.arg n
  rw [← hnorm, Complex.norm_mul_exp_arg_mul_I, hu, hnorm] at hpower
  have hre := congrArg Complex.re hpower
  rw [polar_re] at hre
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  have hc : Real.cos (n * u.arg) = -1 := by
    apply mul_left_cancel₀ (pow_pos hρ n).ne'
    linarith
  have hang : π / n ≤ |u.arg| := by
    apply le_of_not_gt
    intro h
    have habs : |(n : ℝ) * u.arg| < π := by
      rw [abs_mul, abs_of_pos hnR, mul_comm]
      exact (lt_div_iff₀ hnR).mp h
    have hc' := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg ((n : ℝ) * u.arg))
      (le_refl π) habs
    rw [Real.cos_pi, Real.cos_abs, hc] at hc'
    exact (lt_irrefl _ hc')
  have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hnR.le)
    (Complex.abs_arg_le_pi u) hang
  rw [Real.cos_abs] at hc'
  refine ⟨hnorm, ?_⟩
  rw [← Complex.norm_mul_cos_arg u, hnorm]
  exact mul_le_mul_of_nonneg_left hc' hρ.le

/-- The angular bound in `root_geometry` is attained by the root of angle `π/n`. -/
theorem extremal_root {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
    ∃ u : ℂ, u ^ n = -((ρ ^ n : ℝ) : ℂ) ∧ u.re = ρ * Real.cos (π / n) := by
  refine ⟨(ρ : ℂ) * Complex.exp (((π / n : ℝ) : ℂ) * Complex.I), ?_, polar_re ..⟩
  have hθ : (n : ℝ) * (π / n) = π := by
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  rw [polar_power, hθ, Complex.exp_pi_mul_I, mul_neg_one]

private theorem pole_equation {n : ℕ} (hn : 0 < n) {α : ℝ} {z : ℂ} :
    (characteristic n α).eval z = 0 ↔
      z ≠ 0 ∧ ((z - 1) / z) ^ n = -(α : ℂ) := by
  rw [eval_characteristic]
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hn.ne'] at h
    refine ⟨hz, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero n hz)]
    linear_combination h
  · rintro ⟨hz, h⟩
    rw [div_pow, div_eq_iff (pow_ne_zero n hz)] at h
    linear_combination h

private theorem neq_one_of_power {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {u : ℂ} (hu : u ^ n = -((ρ ^ n : ℝ) : ℂ)) : u ≠ 1 := by
  rintro rfl
  have h := congrArg Complex.re hu
  simp only [one_pow, Complex.one_re, Complex.neg_re, Complex.ofReal_re] at h
  linarith [pow_pos hρ n]

private theorem distance_sq (u : ℂ) :
    ‖1 - u‖ ^ 2 = 1 + ‖u‖ ^ 2 - 2 * u.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm]
  simp

private theorem pole_change {z : ℂ} (hz : z ≠ 0) : z = (1 - (z - 1) / z)⁻¹ := by
  field_simp <;> ring

private theorem pole_of_power {n : ℕ} (hn : 0 < n) {α : ℝ} {u : ℂ} (hne : u ≠ 1)
    (hu : u ^ n = -(α : ℂ)) : (characteristic n α).eval (1 - u)⁻¹ = 0 := by
  have hden := sub_ne_zero.mpr hne.symm
  apply (pole_equation hn).mpr
  refine ⟨inv_ne_zero hden, ?_⟩
  convert hu using 2
  field_simp <;> ring

private theorem pole_modulus {u : ℂ} (h : u ≠ 1) :
    ‖(1 - u)⁻¹‖ < 1 ↔ 2 * u.re < ‖u‖ ^ 2 := by
  have hpos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [norm_inv, inv_lt_one₀ hpos]
  have hs := distance_sq u
  constructor <;> intro H <;> nlinarith [sq_nonneg (‖1 - u‖ - 1)]

/-- Root-radius form of the exact threshold. The strict comparison also settles equality. -/
theorem schur_iff_radius {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    SchurStable (characteristic n (ρ ^ n)) ↔ 2 * Real.cos (π / n) < ρ := by
  constructor
  · intro hs
    obtain ⟨u, hu, hre⟩ := extremal_root hn ρ
    have hne := neq_one_of_power hρ hu
    have hb := (pole_modulus hne).mp (hs _ (pole_of_power hn hne hu))
    rw [hre, (root_geometry hn hρ hu).1] at hb
    nlinarith only [hb, hρ]
  · intro hs z hz
    obtain ⟨hz, hu⟩ := (pole_equation hn).mp hz
    have hgeom := root_geometry hn hρ hu
    have hne := neq_one_of_power hρ hu
    rw [pole_change hz, pole_modulus hne, hgeom.1]
    have h := mul_lt_mul_of_pos_right hs hρ
    nlinarith only [h, hgeom.2]

/-- Proposition 4.2 for every order at least two, in the gain variable of the paper. -/
theorem schur_iff_gain {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    SchurStable (characteristic n α) ↔ (2 * Real.cos (π / n)) ^ n < α := by
  have hn' : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by positivity
  have hcos : 0 ≤ Real.cos (π / n) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (div_nonneg Real.pi_pos.le hpos.le)
    · apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hnR)]
  let ρ := α ^ (n : ℝ)⁻¹
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hα _
  have hpow : ρ ^ n = α := Real.rpow_inv_natCast_pow hα.le hn'.ne'
  rw [← hpow, schur_iff_radius hn' hρ, pow_lt_pow_iff_left₀ (by positivity) hρ.le hn'.ne']

theorem order_one {α : ℝ} (hα : 0 < α) : SchurStable (characteristic 1 α) := by
  have H := (schur_iff_radius (n := 1) (by decide) hα).mpr (by
    simp only [Nat.cast_one, div_one, Real.cos_pi]
    linarith)
  simpa using H

theorem order_two {α : ℝ} (hα : 0 < α) : SchurStable (characteristic 2 α) := by
  apply (schur_iff_gain (n := 2) (by decide) hα).mpr
  simpa [Real.cos_pi_div_two] using hα

theorem order_four {α : ℝ} (hα : 0 < α) :
    SchurStable (characteristic 4 α) ↔ 4 < α := by
  rw [schur_iff_gain (by decide : 2 ≤ 4) hα]
  have h : (2 * Real.cos (π / 4)) ^ 4 = 4 := by
    rw [Real.cos_pi_div_four, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    convert congrArg (fun x : ℝ => x ^ 2) h2 using 1 <;> ring
  simp only [Nat.cast_ofNat, h]

theorem order_three {α : ℝ} (hα : 0 < α) :
    SchurStable (characteristic 3 α) ↔ 1 < α := by
  rw [schur_iff_gain (by decide : 2 ≤ 3) hα]
  norm_num [Real.cos_pi_div_three]

theorem order_six {α : ℝ} (hα : 0 < α) :
    SchurStable (characteristic 6 α) ↔ 27 < α := by
  rw [schur_iff_gain (by decide : 2 ≤ 6) hα]
  have h : (2 * Real.cos (π / 6)) ^ 6 = 27 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, mul_pow, Real.sq_cos_pi_div_six]
    norm_num
  simp only [Nat.cast_ofNat, h]

/-- At every positive order the displayed modulus is attained, and bounds every pole. -/
theorem largest_pole_modulus {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGreatest {r : ℝ | ∃ z : ℂ, (characteristic n (ρ ^ n)).eval z = 0 ∧ ‖z‖ = r}
      (Real.sqrt (1 + ρ ^ 2 - 2 * ρ * Real.cos (π / n)))⁻¹ := by
  obtain ⟨v, hv, hva⟩ := extremal_root hn ρ
  have hv1 := neq_one_of_power hρ hv
  have hvnorm := (root_geometry hn hρ hv).1
  have hs : Real.sqrt (1 + ρ ^ 2 - 2 * ρ * Real.cos (π / n)) = ‖1 - v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (1 - v))]
    congr 1
    rw [distance_sq, hvnorm, hva]
    ring
  rw [hs]
  constructor
  · exact ⟨(1-v)⁻¹, pole_of_power hn hv1 hv, norm_inv _⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz, hu⟩ := (pole_equation hn).mp hz
    obtain ⟨hunorm, hure⟩ := root_geometry hn hρ hu
    have d := distance_sq ((z-1)/z)
    have D := distance_sq v
    rw [hunorm] at d
    rw [hvnorm, hva] at D
    have hm : ‖1 - v‖ ≤ ‖1 - (z - 1) / z‖ := by
      nlinarith [norm_nonneg (1 - (z-1)/z), norm_nonneg (1-v)]
    rw [pole_change hz, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hv1.symm)) hm

/-- All the poles, indexed by the `n` equally spaced angles used in the appendix. -/
theorem pole_formula {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    (characteristic n (ρ ^ n)).eval z = 0 ↔
      ∃ k < n, z = (1 - (ρ : ℂ) *
        Complex.exp ((((2 * k + 1) * π / n : ℝ) : ℂ) * Complex.I))⁻¹ := by
  letI : NeZero n := ⟨hn.ne'⟩
  let v : ℂ := (ρ : ℂ) * Complex.exp (((π / n : ℝ) : ℂ) * Complex.I)
  let ζ : ℂ := Complex.exp (2 * π * Complex.I / n)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : v ^ n = -((ρ ^ n : ℝ) : ℂ) := by
    dsimp [v]
    rw [polar_power, show (n : ℝ) * (π / n) = π by
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne'],
      Complex.exp_pi_mul_I, mul_neg_one]
  have hv0 : v ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have phase (k : ℕ) : v * ζ ^ k =
      (ρ : ℂ) * Complex.exp ((((2*k+1)*π/n : ℝ) : ℂ)*Complex.I) := by
    dsimp [v, ζ]
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    field_simp
    ring
  constructor
  · intro hz
    obtain ⟨hz, hu⟩ := (pole_equation hn).mp hz
    have hunit : (((z - 1) / z) / v) ^ n = 1 := by
      rw [div_pow, hu, ← hv, div_self (pow_ne_zero n hv0)]
    obtain ⟨k, hk, he⟩ := hζ.eq_pow_of_pow_eq_one hunit
    refine ⟨k, hk, ?_⟩
    have H : v * ζ ^ k = (z - 1) / z := by
      rw [show ζ ^ k = _ from he]
      field_simp <;> ring
    rw [← phase, H]
    exact pole_change hz
  · rintro ⟨k, _, rfl⟩
    rw [← phase]
    have hh : (v * ζ ^ k) ^ n = -((ρ ^ n : ℝ) : ℂ) := by
      rw [mul_pow, pow_right_comm, show ζ ^ n = 1 from hζ.pow_eq_one, one_pow, mul_one, hv]
    exact pole_of_power hn (neq_one_of_power hρ hh) hh

end Joint.BackwardEuler
end
end CombinedSource27

/-! Source module Joint.BackwardEulerAsymptotic -/
section CombinedSource28

/-! Quantitative log expansion for the high-order threshold and first control samples. -/

noncomputable section

open Real Filter Asymptotics
open scoped Topology

namespace Joint.BackwardEuler

private theorem cos_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 := by
  let t : ℂ := (x : ℂ) * Complex.I
  have ht : ‖t‖ = x := by simp [t, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  let S : ℂ := ∑ m ∈ Finset.range 6, t ^ m / m.factorial
  have hS : S.re = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    norm_num [S, t, Finset.sum_range_succ, Nat.factorial, pow_succ, Complex.div_re,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have h := (Complex.abs_re_le_norm (Complex.exp t - S)).trans
    (Complex.exp_bound (n := 6) (ht ▸ hx') (by decide))
  rw [Complex.sub_re, hS, show (Complex.exp t).re = Real.cos x from Complex.exp_ofReal_mul_I_re x,
    ht] at h
  norm_num [Nat.factorial] at h
  linarith [pow_nonneg hx 6]

private theorem log_cos_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |Real.log (Real.cos x) + x ^ 2 / 2 + x ^ 4 / 12| ≤ 4 * x ^ 6 := by
  have hx1 : x ≤ 1 := by linarith
  let u := 1 - Real.cos x
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one x)
  have hc := Real.cos_bound (x := x) (by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx] at hc
  have hsq : x ^ 2 ≤ 1/4 := by nlinarith [mul_self_le_mul_self hx hx']
  have h4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - x ^ 2 by linarith)]
  have hud : |u - x ^ 2 / 2| ≤ x ^ 4 := by
    rw [show u - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) by dsimp [u]; ring, abs_neg]
    linarith [pow_nonneg hx 4]
  have hub : u ≤ x ^ 2 := by
    have := (abs_le.mp hc).1
    dsimp [u]
    nlinarith only [this, h4, sq_nonneg x]
  have hlu := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg hu]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg hu] at hlu
  have hlu' : |Real.log (Real.cos x) + u + u ^ 2 / 2| ≤ 2 * x ^ 6 := by
    have hden : 0 < 1-u := by linarith
    have h3 : u ^ 3 ≤ x ^ 6 := by
      convert pow_le_pow_left₀ hu hub 3 using 1; ring
    have hfrac : u ^ 3 / (1 - u) ≤ 2 * x ^ 6 := by
      apply (div_le_iff₀ hden).mpr
      calc
        u^3 ≤ x^6 := h3
        _ = 2 * x^6 * (1/2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hu2 : u ≤ 1/2 := hub.trans (hsq.trans (by norm_num))
          exact (le_sub_comm).mpr (hu2.trans (by norm_num))
    convert hlu.trans hfrac using 2
    rw [show 1 - u = Real.cos x by simp [u]]
    ring
  have hs : |u ^ 2/2 - x ^ 4/8| ≤ x ^ 6 := by
    rw [show u ^ 2/2 - x ^ 4/8 = (u - x ^ 2/2) * ((u + x ^ 2/2)/2) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ (u + x ^ 2/2)/2 by positivity)]
    calc
      _ ≤ x ^ 4 * (x ^ 2) := by
        apply mul_le_mul hud _ (by positivity) (by positivity)
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        calc
          _ ≤ x^2 + x^2 := add_le_add hub (half_le_self (sq_nonneg x))
          _ = _ := by ring
      _ = _ := by ring
  have hc6 := cos_remainder hx hx1
  have hdecomp : Real.log (Real.cos x) + x ^ 2 / 2 + x ^ 4 / 12 =
      (Real.log (Real.cos x) + u + u ^ 2/2) +
      (Real.cos x - (1 - x ^ 2/2 + x ^ 4/24)) - (u ^ 2/2 - x ^ 4/8) := by
    dsimp [u]
    ring
  rw [hdecomp]
  exact (abs_sub _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans (by linarith only [hlu', hc6, hs]))

/-- Remainder in the logarithm of the normalized large-order threshold. -/
def logRemainder (n : ℕ) : ℝ :=
  n * Real.log (Real.cos (π / n)) + π ^ 2 / (2 * n) + π ^ 4 / (12 * (n : ℝ) ^ 3)

theorem logRemainder_isBigO :
    logRemainder =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 5) := by
  apply Asymptotics.IsBigO.of_bound (4 * π ^ 6)
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have h := log_cos_remainder (x := π / n) (by positivity)
    ((div_le_iff₀ hpos).mpr (by linarith [Real.pi_lt_four]))
  have hR : logRemainder n =
      n * (Real.log (Real.cos (π / n)) + (π / n) ^ 2/2 + (π / n) ^ 4/12) := by
    unfold logRemainder
    field_simp

  rw [Real.norm_eq_abs, Real.norm_eq_abs, hR, abs_mul, abs_of_pos hpos,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 5)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by field_simp

/-- Exact exponential form of the threshold whose exponent has the controlled remainder above. -/
theorem gain_expansion {n : ℕ} (hn : 3 ≤ n) :
    (2 * Real.cos (π / n)) ^ n =
      2 ^ n * Real.exp (-(π ^ 2 / (2 * n)) - π ^ 4 / (12 * (n : ℝ) ^ 3) + logRemainder n) := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hc : 0 < Real.cos (π / n) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (by positivity)
    · apply (div_lt_iff₀ hpos).mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hN), Real.pi_pos]
  unfold logRemainder
  rw [show -(π ^ 2 / (2 * n)) - π ^ 4 / (12 * (n : ℝ) ^ 3) +
    (n * Real.log (Real.cos (π/n)) + π ^ 2/(2*n) + π ^ 4 / (12*(n : ℝ)^3)) =
      n * Real.log (Real.cos (π/n)) by ring, Real.exp_nat_mul, Real.exp_log hc, mul_pow]

/-- At the first tick of proportional feedback the model feeds back its direct term. -/
theorem proportional_first_sample {K γ u : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (h : u = K * (1 - γ * u)) : u = K / (1 + K * γ) := by
  apply (eq_div_iff (by positivity : 1 + K * γ ≠ 0)).mpr
  linarith

/-- This limit also applies to the single-rate integral loop with direct term `2γ`. -/
theorem first_sample_limit {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun K : ℝ => K / (1 + K * γ)) atTop (𝓝 (1 / γ)) := by
  have h : Tendsto (fun K : ℝ => K⁻¹ + γ) atTop (𝓝 (0 + γ)) :=
    tendsto_inv_atTop_zero.add_const _
  have hlim := h.inv₀ (by simpa using hγ.ne')
  simp only [zero_add] at hlim
  rw [one_div]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  field_simp


/-- For the synchronized integral loop the two model contributions make the first-sample
denominator `1 + 2βγ`. -/
theorem synchronized_first_sample {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (h : u = β * (1 - 2*γ*u)) : u = β / (1 + 2*β*γ) := by
  convert proportional_first_sample hβ (mul_pos (by norm_num : (0:ℝ)<2) hγ) h using 2 <;> ring

theorem synchronized_first_sample_limit {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun β : ℝ => β / (1+2*β*γ)) atTop (𝓝 (1/(2*γ))) := by
  convert first_sample_limit (mul_pos (by norm_num : (0:ℝ)<2) hγ) using 1
  funext β
  ring

end Joint.BackwardEuler
end
end CombinedSource28

/-! Source module Joint.CascadeGain -/
section CombinedSource29

/-!
Exact frequency inequalities for the fixed nominal first-order predictor.
The input to the final theorem is the squared-magnitude majorant for the
physical plant. The sampled impulse-response proof of that majorant is in
Joint.CascadeMoments and Joint.CascadeHeld.
-/

namespace CascadeGain

open Complex
open scoped ComplexConjugate

def num (x : ℂ) : ℂ := 6 - x - x ^ 2
def baseDen (x : ℂ) : ℂ := 26 - 21 * x + 2 * x ^ 2 + x ^ 3
def den (t : ℝ) (x : ℂ) : ℂ := baseDen x + (t : ℂ) * (1 - x)

private theorem circle {x : ℂ} (hx : ‖x‖ = 1) : x.re ^ 2 + x.im ^ 2 - 1 = 0 := by
  have h := Complex.sq_norm_sub_sq_re x
  rw [hx] at h
  linarith

/-- Base gain design: the nonnegative gap is an exact polynomial in the cosine. -/
theorem base_gap {x : ℂ} (hx : ‖x‖ = 1) :
    ‖baseDen x‖ ^ 2 - 4 * ‖num x‖ ^ 2 =
      4 * (1 - x.re) * (5 - 4*x.re) * (13*x.re + 43) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num [num, baseDen, pow_succ,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  linear_combination
    (x.re^4 + 4*x.re^3 + 2*x.re^2*x.im^2 - 41*x.re^2 + 4*x.re*x.im^2 -
      244*x.re + x.im^4 + 43*x.im^2 + 328) * circle hx

/-- The extra feedback parameter increases the squared denominator. -/
theorem cross_term {x : ℂ} (hx : ‖x‖ = 1) :
    (baseDen x * conj (1 - x)).re =
      2 * (1-x.re) * (23 - 3*x.re - 2*x.re^2) := by
  norm_num [baseDen, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im]
  linear_combination (-x.re^2 - 5*x.re + x.im^2 + 20) * circle hx

theorem num_norm_le {x : ℂ} (hx : ‖x‖ = 1) : ‖num x‖ ≤ 8 := by
  calc
    ‖num x‖ ≤ ‖6 - x‖ + ‖x^2‖ := norm_sub_le _ _
    _ ≤ (‖(6:ℂ)‖ + ‖x‖) + ‖x^2‖ := by gcongr; exact norm_sub_le _ _
    _ = _ := by norm_num [norm_pow,hx]

theorem den_envelope {x : ℂ} (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    4*‖num x‖^2 + t^2*‖1-x‖^2 ≤ ‖den t x‖^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ((Complex.abs_re_le_norm x).trans hx.le)
  have hc : x.re ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1+x.re)]
  have g : 0 ≤ 4*(1-x.re)*(5-4*x.re)*(13*x.re+43) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have cr : 0 ≤ (baseDen x * conj (1-x)).re := by
    rw [cross_term hx]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hex : ‖den t x‖^2 = ‖baseDen x‖^2 + t^2*‖1-x‖^2 +
      2*t*(baseDen x * conj (1-x)).re := by
    rw [den,Complex.sq_norm,Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,map_mul, Complex.conj_ofReal]
    rw [← mul_assoc, mul_comm (baseDen x) (t:ℂ),mul_assoc,Complex.re_ofReal_mul]
    ring
  rw [hex]
  nlinarith [base_gap hx,mul_nonneg ht cr]

/-- The exposed feedback transfer has no denominator zero in the closed delay disk. -/
theorem den_ne_zero {x : ℂ} (hx : ‖x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    den t x ≠ 0 := by
  intro hz
  have he : (((26+t:ℝ):ℂ)) = ((21+t:ℝ):ℂ)*x - 2*x^2 - x^3 := by
    push_cast
    unfold den baseDen at hz
    linear_combination hz
  have h2 : ‖x‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h3 : ‖x‖^3 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 3
  have h := calc
    ‖(((26+t:ℝ):ℂ))‖ = ‖((21+t:ℝ):ℂ)*x - 2*x^2 - x^3‖ := congrArg norm he
    _ ≤ ‖((21+t:ℝ):ℂ)*x - 2*x^2‖ + ‖x^3‖ := norm_sub_le _ _
    _ ≤ ‖((21+t:ℝ):ℂ)*x‖ + ‖(2:ℂ)*x^2‖ + ‖x^3‖ :=
      add_le_add_right (norm_sub_le _ _) _
  simp only [norm_mul,norm_pow, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 26+t),
    abs_of_nonneg (by linarith : 0 ≤ 21+t)] at h
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 21+t by linarith)]

/-- Unit-normalized plant response gives equality at DC. -/
theorem dc_attains_half (t : ℝ) : num 1 / den t 1 = (1/2 : ℂ) := by
  norm_num [num,den,baseDen]

/-- Every plant frequency response satisfying the majorant has normalized return
gain at most one half; C may be zero for positive sampled impulse responses. -/
theorem half_gain {x p : ℂ} (hx : ‖x‖ = 1) {C t : ℝ} (hC : 0 ≤ C)
    (ht : 16*Real.sqrt C ≤ t)
    (hp : ‖p‖^2 ≤ 1+C*‖1-x‖^2) :
    ‖p * num x / den t x‖ ≤ 1/2 := by
  have ht0 : 0 ≤ t := (mul_nonneg (by norm_num : (0:ℝ)≤16) (Real.sqrt_nonneg C)).trans ht
  have ht2 : 256*C ≤ t^2 := by
    nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg C] : -t ≤ 16*Real.sqrt C) ht,
      Real.sq_sqrt hC]
  have hN : ‖num x‖^2 ≤ 64 := by
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (num x)] : -(8:ℝ) ≤ ‖num x‖) (num_norm_le hx)]
  have hscale : 4*‖num x‖^2*C ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right hN hC]
  have he := den_envelope hx ht0
  have h := mul_le_mul_of_nonneg_right hscale (sq_nonneg ‖1-x‖)
  have hprod := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0:ℝ)≤4) (sq_nonneg ‖num x‖))
  have hs : (2*(‖p‖*‖num x‖))^2 ≤ ‖den t x‖^2 := by nlinarith only [he,h,hprod]
  have hlin : 2*(‖p‖*‖num x‖) ≤ ‖den t x‖ := le_of_sq_le_sq hs (norm_nonneg _)
  rw [norm_div,norm_mul]
  apply (div_le_iff₀ (norm_pos_iff.mpr (den_ne_zero hx.le ht0))).mpr
  linarith

end CascadeGain
end CombinedSource29

/-! Source module Joint.CascadeMoments -/
section CombinedSource30

/-! A uniform second-moment frequency bound for a signed sequence of held-output coefficients. -/
namespace CascadeMoment

open Complex Filter
open scoped BigOperators ComplexConjugate Topology

private theorem power_chord {x : ℂ} (hx : ‖x‖ = 1) (k : ℕ) :
    ‖1-x^k‖ ≤ (k:ℝ)*‖1-x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 1-x^(k+1)=(1-x^k)+x^k*(1-x) := by ring
    rw [e, Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (by simp [norm_mul,norm_pow,hx]))

private theorem two_power_chord {x : ℂ} (hx : ‖x‖ = 1) (i j : ℕ) :
    ‖x^i-x^j‖^2 ≤ ((i:ℝ)^2 + (j:ℝ)^2) * ‖1-x‖^2 := by
  wlog hij : i ≤ j generalizing i j
  · rw [norm_sub_rev, add_comm]; exact this j i (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  have he : x^i-x^(i+k)=x^i*(1-x^k) := by rw [pow_add]; ring
  rw [he,norm_mul,norm_pow,hx,one_pow,one_mul,Nat.cast_add]
  have h := power_chord hx k
  have hs := sq_le_sq' (by linarith [norm_nonneg (1-x^k),mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (norm_nonneg (1-x))] :
    -((k:ℝ)*‖1-x‖) ≤ ‖1-x^k‖) h
  have hh : (k:ℝ)^2 ≤ (i:ℝ)^2 + ((i:ℝ)+(k:ℝ))^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) k),sq_nonneg (i:ℝ)]
  nlinarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg ‖1-x‖)]

private theorem pair_bound {x : ℂ} (hx : ‖x‖=1) (i j : ℕ) (u v : ℝ) :
    u*v*((x^i * conj (x^j)).re - 1) ≤
      |u| * |v| * ((i:ℝ)^2+(j:ℝ)^2)*‖1-x‖^2/2 := by
  have e := Complex.normSq_sub (x^i) (x^j)
  simp only [← Complex.sq_norm,norm_pow,hx,one_pow] at e
  have h := two_power_chord hx i j
  have hh : -(u*v) ≤ |u| * |v| := by rw [←abs_mul]; exact neg_le_abs _
  nlinarith only [congrArg (fun q : ℝ => (u*v)*q) e,
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x^i-x^j‖),
    mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg u) (abs_nonneg v))]

theorem finite_majorant (s : Finset ℕ) (b : ℕ → ℝ) {x : ℂ} (hx : ‖x‖=1) :
    ‖∑ i ∈ s,(b i : ℂ)*x^i‖^2 ≤ (∑ i ∈ s,b i)^2 +
      (∑ i ∈ s,|b i|)*(∑ i ∈ s,(i:ℝ)^2*|b i|)*‖1-x‖^2 := by
  let P := ∑ i ∈ s,(b i:ℂ)*x^i
  have he : ‖P‖^2 = (P*conj P).re := by simp [Complex.mul_conj,Complex.sq_norm]
  have hh : ‖P‖^2-(∑ i ∈ s,b i)^2 =
       ∑ i ∈ s, ∑ j ∈ s,b i*b j*((x^i*conj (x^j)).re-1) := by
    rw [he]; dsimp only [P]
    simp only [pow_two, map_sum,Finset.sum_mul_sum,Complex.re_sum,←Finset.sum_sub_distrib,
      map_mul,Complex.conj_ofReal]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [show (b i:ℂ)*x^i*((b j:ℂ)*conj (x^j)) =
      (((b i*b j:ℝ)):ℂ)*(x^i*conj (x^j)) by push_cast; ring,Complex.re_ofReal_mul]
    ring
  have hav := Finset.sum_le_sum (s:=s) (fun i _ =>
    Finset.sum_le_sum (s:=s) (fun j _ => pair_bound hx i j (b i) (b j)))
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, |b i| * |b j| * ((i:ℝ)^2+(j:ℝ)^2)*‖1-x‖^2/2) =
      (∑ i ∈ s,|b i|)*(∑ i ∈ s,(i:ℝ)^2*|b i|)*‖1-x‖^2 := by
    let A := ∑ i ∈ s, |b i|
    let B := ∑ i ∈ s, (i:ℝ)^2*|b i|
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, (((i:ℝ)^2*|b i|)*|b j|+|b i| * ((j:ℝ)^2*|b j|))*(‖1-x‖^2/2) := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        ring
      _ = (B*A + A*B)*(‖1-x‖^2/2) := by
        simp only [B,A,Finset.sum_mul_sum,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,add_mul]
        congr 1 <;> apply Finset.sum_comm
      _ = _ := by dsimp [B,A]; ring
  rw [hsplit,←hh] at hav
  change ‖P‖^2 ≤ _
  linarith

/-- The full signed series; positive or negative individual coefficients are allowed. -/
theorem signed_moment_majorant (b : ℕ → ℝ) (hb : Summable (fun i => |b i|))
    (hm : Summable (fun i : ℕ => (i:ℝ)^2*|b i|)) {x : ℂ} (hx : ‖x‖=1) :
    ‖∑' i : ℕ,(b i : ℂ)*x^i‖^2 ≤ (∑' i, b i)^2 +
      (∑' i,|b i|)*(∑' i : ℕ,(i:ℝ)^2*|b i|)*‖1-x‖^2 := by
  have hp : Summable (fun i => (b i:ℂ)*x^i) := by
    apply Summable.of_norm
    simpa [norm_mul,norm_pow,hx,Complex.norm_real,Real.norm_eq_abs] using hb
  have hk : Summable b := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using hb
  exact le_of_tendsto_of_tendsto' (hp.hasSum.tendsto_sum_nat.norm.pow 2)
    ((hk.hasSum.tendsto_sum_nat.pow 2).add
      ((hb.hasSum.tendsto_sum_nat.mul hm.hasSum.tendsto_sum_nat).mul_const _))
    (fun n => finite_majorant (Finset.range n) b hx)

end CascadeMoment
end CombinedSource30

/-! Source module Joint.CascadeHeld -/
section CombinedSource31

/-! Integrals of a causal impulse response in the bins cut out by a held input.
The half-open intervals assign command jumps to a single bin; endpoints are
Lebesgue-null. All bounds below use the original continuous impulse response. -/
noncomputable section
namespace Joint.CascadeHeld
open Set MeasureTheory
open scoped BigOperators

def edge (H θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ((n : ℝ)+θ)*H

def bin (H θ : ℝ) (n : ℕ) := Ico (edge H θ n) (edge H θ (n+1))

def coeff (g : ℝ → ℝ) (H θ : ℝ) (n : ℕ) : ℝ := ∫ s in bin H θ n, g s

private theorem edge_mono {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) : Monotone (edge H θ) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simpa [edge] using mul_nonneg hθ hH.le
  | succ n => simp only [edge,Nat.cast_succ]; nlinarith

private theorem bin_subset {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (n : ℕ) :
    bin H θ n ⊆ Ici 0 := by
  intro s hs
  exact le_trans (edge_mono hH hθ (Nat.zero_le n)) hs.1

private theorem bin_meas (H θ : ℝ) (n : ℕ) : MeasurableSet (bin H θ n) := measurableSet_Ico

private theorem bin_disjoint {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) :
    Pairwise (fun i j => Disjoint (bin H θ i) (bin H θ j)) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  exact Set.disjoint_left.mpr fun s hsi hsj =>
    (not_lt_of_ge ((edge_mono hH hθ (Nat.succ_le_of_lt h)).trans hsj.1)) hsi.2

private theorem bins_cover {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) :
    (⋃ n, bin H θ n) = Ici 0 := by
  refine le_antisymm (iUnion_subset fun n => bin_subset hH hθ n) ?_
  intro s hs
  obtain ⟨n,hn⟩ := exists_nat_gt (s/H)
  have he : s < edge H θ (n+1) := by
    change s < ((n:ℝ)+θ)*H
    have := (div_lt_iff₀ hH).mp hn
    nlinarith [mul_nonneg hθ hH.le]
  have hb : s ∈ Ico (edge H θ 0) (edge H θ (n+1)) := ⟨hs,he⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (Ico_subset_biUnion_Ico (n+1) (edge H θ) hb)
  exact mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).choose_spec⟩

/-- The held coefficients sum to the continuous DC gain for every measurement phase. -/
theorem coeff_hasSum {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0)) : HasSum (coeff g H θ) (∫ s in Ici 0, g s) := by
  have hu := bins_cover hH hθ
  have h := hasSum_integral_iUnion (bin_meas H θ) (bin_disjoint hH hθ) (hu ▸ hg)
  simpa only [hu,coeff] using h

/-- Splitting the physical convolution integral produces the series of held commands.
`history` is the input as a function of age at the selected sampling instant. -/
theorem held_convolution {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (g history : ℝ → ℝ) (u : ℕ → ℝ)
    (hseg : ∀ i, ∀ s ∈ bin H θ i, history s = u i)
    (hi : IntegrableOn (fun s => history s * g s) (Ici 0)) :
    HasSum (fun i => u i * coeff g H θ i) (∫ s in Ici 0, history s * g s) := by
  have h := coeff_hasSum hH hθ _ hi
  convert h using 1
  ext i
  unfold coeff
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (bin_meas _ _ _)
  intro s hs
  change u i * g s = history s * g s
  rw [hseg i s hs]

/-- For bounded commands, the integrability hypothesis of `held_convolution`
follows from the continuous impulse mass and the partition alone. -/
theorem bounded_held_convolution {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (g history : ℝ → ℝ) (u : ℕ → ℝ) (hg : IntegrableOn g (Ici 0))
    (hseg : ∀ i, ∀ s ∈ bin H θ i, history s = u i) (B : ℝ) (hB : ∀ i, |u i| ≤ B) :
    HasSum (fun i => u i * coeff g H θ i) (∫ s in Ici 0, history s * g s) := by
  apply held_convolution hH hθ g history u hseg
  rw [← bins_cover hH hθ]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro i
    apply (integrableOn_congr_fun (g := fun s => u i * g s) _ (bin_meas H θ i)).mpr
    · exact (hg.mono_set (bin_subset hH hθ i)).const_mul _
    · intro s hs; change history s * g s = _; rw [hseg i s hs]
  · have hs := (coeff_hasSum hH hθ (fun s => |g s|) hg.abs).summable.mul_left B
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun s => norm_nonneg _) (fun i => ?_) hs
    calc
      _ = ∫ s in bin H θ i, |u i| * |g s| := by
        apply setIntegral_congr_fun (bin_meas _ _ _)
        intro s hs; simp [hseg i s hs,Real.norm_eq_abs,abs_mul]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_right (hB i)
          (setIntegral_nonneg (bin_meas _ _ _) (fun s _ => abs_nonneg (g s)))

/-- Which held command is active at age `s` in the open interior of a bin. -/
private theorem held_floor {H θ : ℝ} (hH : 0 < H) (hθ : θ < 1)
    (ℓ : ℤ) (i : ℕ) {s : ℝ} (hs : s ∈ Ioo (edge H θ i) (edge H θ (i+1))) :
    ⌊(ℓ:ℝ)+θ-s/H⌋ = ℓ-(i:ℤ) := by
  apply Int.floor_eq_iff.mpr
  cases i with
  | zero =>
    obtain ⟨hl,hu⟩ := hs
    simp only [edge,Nat.cast_zero,zero_add] at hl hu
    have hs0 := div_pos hl hH
    have hsu := (div_lt_iff₀ hH).mpr hu
    push_cast; constructor <;> linarith
  | succ i =>
    obtain ⟨hl,hu⟩ := hs
    simp only [edge,Nat.cast_succ] at hl hu
    have hsl := (lt_div_iff₀ hH).mpr hl
    have hsu := (div_lt_iff₀ hH).mpr hu
    push_cast; constructor <;> linarith

/-- The measured physical convolution at clock time `(ℓ+θ)H` for the
zero-order-held input `t ↦ u ⌊t/H⌋`. Handles phase zero and all command jumps. -/
theorem clocked_held_sample {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (hlt : θ < 1)
    (ℓ : ℤ) (g : ℝ → ℝ) (hg : IntegrableOn g (Ici 0))
    (u : ℤ → ℝ) (B : ℝ) (hB : ∀ i, |u i| ≤ B) :
    HasSum (fun n : ℕ => u (ℓ-(n:ℤ)) * coeff g H θ n)
      (∫ s in Ici 0, u ⌊(((ℓ:ℝ)+θ)*H-s)/H⌋ * g s) := by
  let w (s : ℝ) := u ⌊(ℓ:ℝ)+θ-s/H⌋
  have hw : Measurable w := (measurable_of_countable u).comp
    (Int.measurable_floor.comp (show Measurable (fun s : ℝ => (ℓ:ℝ)+θ-s/H) by fun_prop))
  have hi := hg.bdd_mul hw.aestronglyMeasurable ⟨B,fun s => by simpa [w,Real.norm_eq_abs] using hB ⌊(ℓ:ℝ)+θ-s/H⌋⟩
  have h := coeff_hasSum hH hθ _ hi
  have he (s : ℝ) : (((ℓ:ℝ)+θ)*H-s)/H = (ℓ:ℝ)+θ-s/H := by field_simp [hH.ne']
  simp only [he]
  convert h using 1
  ext i
  unfold coeff bin
  rw [← integral_const_mul, integral_Ico_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [w,held_floor hH hlt ℓ i hs]

/-- A nonnegative causal impulse response makes each held command weight nonnegative. -/
theorem coeff_nonneg {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (g : ℝ → ℝ)
    (hg : ∀ s ∈ Ici 0, 0 ≤ g s) (n : ℕ) : 0 ≤ coeff g H θ n :=
  setIntegral_nonneg (bin_meas _ _ _) fun s hs => hg s (bin_subset hH hθ n hs)

private theorem coeff_abs_le (g : ℝ → ℝ) (H θ : ℝ) (n : ℕ) :
    |coeff g H θ n| ≤ coeff (fun s => |g s|) H θ n := by
  simpa only [coeff, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict (bin H θ n)) g)

/-- Total variation of the sampled coefficients is at most the continuous absolute mass. -/
theorem abs_mass_bound {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0)) :
    Summable (fun n => |coeff g H θ n|) ∧
      (∑' n, |coeff g H θ n|) ≤ ∫ s in Ici 0, |g s| := by
  have hs := coeff_hasSum hH hθ (fun s => |g s|) hg.abs
  have hb := coeff_abs_le g H θ
  have ha := Summable.of_nonneg_of_le (fun n => abs_nonneg _) hb hs.summable
  exact ⟨ha,hs.tsum_eq ▸ ha.tsum_le_tsum hb hs.summable⟩

private theorem index_le {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (n : ℕ)
    {s : ℝ} (hs : s ∈ bin H θ n) : (n : ℝ) ≤ 1 + s/H := by
  cases n with
  | zero => have h := bin_subset hH hθ 0 hs; change 0 ≤ s at h; simp; positivity
  | succ n =>
    have he := hs.1
    change ((n:ℝ)+θ)*H ≤ s at he
    have hh := (le_div_iff₀ hH).2 he
    push_cast; linarith

/-- The physical weighted integral bounds the full discrete second absolute moment. -/
theorem second_moment_bound {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0))
    (hm : IntegrableOn (fun s => (1+s/H)^2 * |g s|) (Ici 0)) :
    Summable (fun n : ℕ => (n:ℝ)^2 * |coeff g H θ n|) ∧
      (∑' n : ℕ, (n:ℝ)^2 * |coeff g H θ n|) ≤ ∫ s in Ici 0, (1+s/H)^2 * |g s| := by
  have hs := coeff_hasSum hH hθ _ hm
  have hb (n : ℕ) : (n:ℝ)^2 * |coeff g H θ n| ≤
      coeff (fun s => (1+s/H)^2 * |g s|) H θ n := by
    refine (mul_le_mul_of_nonneg_left (coeff_abs_le g H θ n) (sq_nonneg _)).trans ?_
    unfold coeff
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hg.mono_set (bin_subset hH hθ n)).abs.const_mul _)
      (hm.mono_set (bin_subset hH hθ n)) (bin_meas _ _ _)
    intro s hbin
    have hi := index_le hH hθ n hbin
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hi 2) (abs_nonneg _)
  have ha := Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hb hs.summable
  exact ⟨ha,hs.tsum_eq ▸ ha.tsum_le_tsum hb hs.summable⟩

/-- The measured plant gain is bounded by the impulse mass on the unit circle,
with equality at DC. This formulation avoids any rational transfer assumption. -/
theorem positive_phase_gain {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0)) (hpos : ∀ s ∈ Ici 0, 0 ≤ g s) :
    (∀ x : ℂ, ‖x‖ = 1 → ‖∑' n : ℕ, (coeff g H θ n : ℂ) * x^n‖ ≤ ∫ s in Ici 0, g s) ∧
      (∑' n : ℕ, (coeff g H θ n : ℂ) * (1:ℂ)^n) = ((∫ s in Ici 0, g s : ℝ) : ℂ) := by
  have hs := coeff_hasSum hH hθ g hg
  constructor
  · intro x hx
    have he (n : ℕ) : ‖(coeff g H θ n : ℂ)*x^n‖ = coeff g H θ n := by
      simp only [norm_mul,norm_pow,hx,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (coeff_nonneg hH hθ g hpos n)]
    have hb := norm_tsum_le_tsum_norm (f := fun n : ℕ => (coeff g H θ n : ℂ)*x^n)
      (by simpa only [he] using hs.summable)
    simpa only [he,hs.tsum_eq] using hb
  · simpa only [one_pow,mul_one] using (Complex.hasSum_ofReal.mpr hs).tsum_eq

/-- Impulse of a unit-DC first-order lag on the causal half-line. -/
def lagImpulse (T s : ℝ) : ℝ := T⁻¹ * Real.exp ((-T⁻¹)*s)

/-- The nonempty cascade, described by convolution of its actual exponential kernels. -/
def cascadeImpulse (T : ℝ) : List ℝ → ℝ → ℝ
  | [] => lagImpulse T
  | S :: tail => posConvolution (cascadeImpulse T tail) (lagImpulse S)
      (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem lag_integrable {T : ℝ} (hT : 0 < T) : IntegrableOn (lagImpulse T) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)) 0).const_mul T⁻¹

private theorem lag_mass {T : ℝ} (hT : 0 < T) : (∫ s in Ioi 0, lagImpulse T s) = 1 := by
  simp only [lagImpulse, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)),
    mul_zero, Real.exp_zero]
  field_simp

/-- Integrability, exact DC mass and strict positivity on every positive time,
for a cascade of arbitrary finite order and arbitrary positive time constants. -/
theorem cascade_density {T : ℝ} (hT : 0 < T) (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) :
    IntegrableOn (cascadeImpulse T tail) (Ioi 0) ∧
    (∫ s in Ioi 0, cascadeImpulse T tail s) = 1 ∧
    (∀ s, 0 ≤ s → 0 ≤ cascadeImpulse T tail s) ∧
    (∀ s, 0 < s → 0 < cascadeImpulse T tail s) := by
  induction tail with
  | nil =>
    refine ⟨lag_integrable hT, lag_mass hT, ?_, ?_⟩
    · intro s _; exact (mul_pos (inv_pos.mpr hT) (Real.exp_pos _)).le
    · intro s _; exact mul_pos (inv_pos.mpr hT) (Real.exp_pos _)
  | cons S tail ih =>
    have hS := hTail S (by simp)
    obtain ⟨hi,hm,_,hp⟩ := ih (fun t ht => hTail t (List.mem_cons_of_mem S ht))
    have hsi := lag_integrable hS
    have hs (x : ℝ) (hx : 0 < x) : 0 < cascadeImpulse T (S::tail) x := by
      rw [cascadeImpulse, posConvolution, indicator_of_mem (mem_Ioi.mpr hx)]
      change 0 < ∫ s in (0:ℝ)..x, cascadeImpulse T tail s * lagImpulse S (x-s)
      have hf : IntervalIntegrable (cascadeImpulse T tail) volume 0 x :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (hi.mono_set (fun _ h => h.1))
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        (hf.mul_continuousOn (show Continuous (fun s => lagImpulse S (x-s)) by unfold lagImpulse; fun_prop).continuousOn)
        _ hx
      exact fun s h => mul_pos (hp s h.1) (mul_pos (inv_pos.mpr hS) (Real.exp_pos _))
    refine ⟨(integrable_posConvolution hi hsi _).integrableOn, ?_, ?_, hs⟩
    · have ha := integral_posConvolution hi hsi (ContinuousLinearMap.mul ℝ ℝ)
      rw [hm,lag_mass hS] at ha
      calc
        _ = ∫ y in Ioi 0, ∫ s in (0:ℝ)..y,
            (ContinuousLinearMap.mul ℝ ℝ) (cascadeImpulse T tail s) (lagImpulse S (y-s)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          simp only [cascadeImpulse,posConvolution,indicator_of_mem hy]
        _ = 1 := by simpa using ha
    · intro s hs0
      rcases eq_or_lt_of_le hs0 with h | h
      · subst s; simp [cascadeImpulse,posConvolution]
      · exact (hs s h).le

/-- For the physical cascade, the continuous model determines the phase gain for
all orders and every positive impulse mass K. No coefficient hypothesis is used. -/
theorem cascade_gain {T H θ K : ℝ} (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (hK : 0 < K) (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) :
    let b := coeff (fun s => K * cascadeImpulse T tail s) H θ
    (∀ x : ℂ, ‖x‖ = 1 → ‖∑' n : ℕ, (b n : ℂ) * x^n‖ ≤ K) ∧
      (∑' n : ℕ, (b n : ℂ) * (1:ℂ)^n) = (K:ℂ) := by
  obtain ⟨hi,hm,hp,_⟩ := cascade_density hT tail hTail
  have hg := positive_phase_gain hH hθ (fun s => K * cascadeImpulse T tail s)
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi).const_mul K)
    (fun s hs => mul_nonneg hK.le (hp s hs))
  simpa only [integral_const_mul,integral_Ici_eq_integral_Ioi,hm,mul_one] using hg

/-- Strict gain below DC away from the zero frequency, using the two consecutive
positive coefficients at lags one and two. -/
theorem strict_phase_of_two_taps (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ n, 0 ≤ b n)
    (h1 : 0 < b 1) (h2 : 0 < b 2) {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) :
    ‖∑' n : ℕ, (b n : ℂ) * x^n‖ < ∑' n, b n := by
  let f (n : ℕ) := (b n : ℂ) * x^n
  have hn (n : ℕ) : ‖f n‖ = b n := by
    simp [f,norm_mul,norm_pow,hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos n)]
  have hf : Summable f := Summable.of_norm (by simpa only [hn] using hb)
  have hRe : x.re < 1 := by
    have he := Complex.normSq_sub (1:ℂ) x
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, hx] at he
    simp only [norm_one,one_pow,one_mul,Complex.conj_re] at he
    have hv := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    nlinarith [sq_pos_of_pos hv]
  have hpair : ‖f 1 + f 2‖ < b 1 + b 2 := by
    have he : f 1 + f 2 = x * ((b 1:ℂ) + (b 2:ℂ)*x) := by simp [f]; ring
    rw [he,norm_mul,hx,one_mul]
    have he2 := Complex.normSq_add ((b 1:ℝ):ℂ) (((b 2:ℝ):ℂ)*x)
    simp only [← Complex.sq_norm,norm_mul,hx,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos h1,abs_of_pos h2, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.conj_re] at he2
    have hprod := mul_pos (mul_pos h1 h2) (sub_pos.mpr hRe)
    nlinarith only [he2,hprod,h1,h2,norm_nonneg ((b 1:ℂ)+(b 2:ℂ)*x),
      sq_nonneg (‖(b 1:ℂ)+(b 2:ℂ)*x‖-(b 1+b 2))]
  have ht := norm_tsum_le_tsum_norm (f := fun n : ℕ => f (n+3))
    (by simpa only [hn] using (summable_nat_add_iff 3).mpr hb)
  simp only [hn] at ht
  change ‖∑' n, f n‖ < ∑' n, b n
  rw [← hf.sum_add_tsum_nat_add 3, ← hb.sum_add_tsum_nat_add 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,zero_add]
  rw [add_assoc (f 0)]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
    ((norm_add_le _ _).trans_lt (by rw [hn]; linarith)) ht)

/-- Every full bin (all positive lags) has strictly positive mass for the cascade,
even when the first, phase-dependent bin has zero width. -/
theorem cascade_tap_pos {T H θ K : ℝ} (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (hK : 0 < K) (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) (n : ℕ) :
    0 < coeff (fun s => K * cascadeImpulse T tail s) H θ (n+1) := by
  obtain ⟨hi,_,_,hp⟩ := cascade_density hT tail hTail
  let u := edge H θ (n+1)
  let v := edge H θ (n+1+1)
  have hu : 0 ≤ u := mul_nonneg (add_nonneg (Nat.cast_nonneg n) hθ) hH.le
  have huv : u < v := by dsimp [u,v,edge]; push_cast; nlinarith
  change 0 < ∫ s in Ico u v, K * cascadeImpulse T tail s
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le huv.le]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ huv
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr
    exact (hi.mono_set (fun _ hs => hu.trans_lt hs.1)).const_mul K
  · exact fun s hs => mul_pos hK (hp s (hu.trans_lt hs.1))

/-- The strict assertion used at the closed upper endpoint of the historical gain range. -/
theorem cascade_gain_off_dc {T H θ K : ℝ} (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (hK : 0 < K) (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) {x : ℂ} (hx : ‖x‖ = 1)
    (hne : x ≠ 1) :
    ‖∑' n : ℕ, (coeff (fun s => K * cascadeImpulse T tail s) H θ n : ℂ) * x^n‖ < K := by
  obtain ⟨hi,hm,hp,_⟩ := cascade_density hT tail hTail
  have hg := coeff_hasSum hH hθ (fun s => K * cascadeImpulse T tail s)
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi).const_mul K)
  rw [integral_const_mul,integral_Ici_eq_integral_Ioi,hm,mul_one] at hg
  refine lt_of_lt_of_eq ?_ hg.tsum_eq
  exact strict_phase_of_two_taps _ hg.summable
    (coeff_nonneg hH hθ _ (fun s hs => mul_nonneg hK.le (hp s hs)))
    (cascade_tap_pos hT hH hθ hK tail hTail 0) (cascade_tap_pos hT hH hθ hK tail hTail 1) hx hne

/-- Exponential weighting for a Laplace integral at a nonnegative real argument. -/
def damp (σ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (-σ*s) * g s

private theorem damp_lag {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T) :
    IntegrableOn (damp σ (lagImpulse T)) (Ioi 0) ∧
      (∫ s in Ioi 0, damp σ (lagImpulse T) s) = (1+T*σ)⁻¹ := by
  have he : damp σ (lagImpulse T) = fun s => T⁻¹ * Real.exp ((-σ-T⁻¹)*s) := by
    funext s
    unfold damp lagImpulse
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have ha : -σ-T⁻¹ < 0 := by linarith [inv_pos.mpr hT]
  rw [he]
  refine ⟨(integrableOn_exp_mul_Ioi ha 0).const_mul _, ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi ha 0,mul_zero,Real.exp_zero]
  have hd : -σ-T⁻¹ = -(1+T*σ)/T := by field_simp [hT.ne']; ring
  rw [hd, div_div_eq_mul_div]
  field_simp [hT.ne',ne_of_gt (show 0 < 1+T*σ by positivity)]


private theorem damp_conv (σ : ℝ) (f g : ℝ → ℝ) :
    damp σ (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) =
      posConvolution (damp σ f) (damp σ g) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · simp only [damp, posConvolution, indicator_of_mem hx, ContinuousLinearMap.mul_apply',
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (-σ*x) * (f s * g (x-s)) =
      (Real.exp (-σ*s) * f s) * (Real.exp (-σ*(x-s)) * g (x-s))
    rw [show -σ*x = -σ*s + -σ*(x-s) by ring,Real.exp_add]; ring
  · simp [damp,posConvolution,hx]

/-- The actual cascade kernel has the transfer advertised in the manuscript on
all nonnegative real Laplace arguments, with no distinct-time-constant assumption. -/
theorem cascade_laplace {T σ : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ) (tail : List ℝ)
    (hTail : ∀ S ∈ tail, 0 < S) :
    IntegrableOn (damp σ (cascadeImpulse T tail)) (Ioi 0) ∧
      (∫ s in Ioi 0, damp σ (cascadeImpulse T tail) s) =
        (1+T*σ)⁻¹ * (tail.map (fun S => (1+S*σ)⁻¹)).prod := by
  induction tail with
  | nil => simpa [cascadeImpulse] using damp_lag hσ hT
  | cons S tail ih =>
    obtain ⟨hi,hm⟩ := ih (fun t ht => hTail t (List.mem_cons_of_mem S ht))
    obtain ⟨hsi,hsm⟩ := damp_lag hσ (hTail S (by simp))
    rw [cascadeImpulse,damp_conv]
    refine ⟨(integrable_posConvolution hi hsi _).integrableOn, ?_⟩
    let L := ContinuousLinearMap.mul ℝ ℝ
    calc
      _ = ∫ y in Ioi 0, ∫ s in (0:ℝ)..y,
          L (damp σ (cascadeImpulse T tail) s) (damp σ (lagImpulse S) (y-s)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        simp only [L,posConvolution,indicator_of_mem hy]
      _ = _ := by
        rw [integral_posConvolution hi hsi,hm,hsm]
        simp [L]; ring

end Joint.CascadeHeld
end
end CombinedSource31

/-! Source module Joint.CascadeFeedback -/
section CombinedSource32

/-! From real sampled impulse weights to the return norm, the unreduced
predictor/plant polynomial, and internal decay of a retained realization. -/
namespace Joint.CascadeFeedback

open Polynomial
noncomputable section

/-- Held plant response, in the unit-delay variable. -/
def response (b : ℕ → ℝ) (x : ℂ) : ℂ := ∑' i : ℕ, (b i : ℂ) * x ^ i

/-- Return of the first-order nominal predictor, calibrated at gain `K`. -/
def loop (b : ℕ → ℝ) (K t : ℝ) (x : ℂ) : ℂ :=
  (response b x / (K : ℂ)) * CascadeGain.num x / CascadeGain.den t x

/-- The actual supremum over all unit-circle frequencies. -/
def returnNorm (F : ℂ → ℂ) : ℝ := sSup ((fun x => ‖F x‖) '' Metric.sphere 0 1)

theorem response_one {b : ℕ → ℝ} {K : ℝ} (h : HasSum b K) : response b 1 = K := by
  simp only [response, one_pow, mul_one]
  exact (Complex.hasSum_ofReal.mpr h).tsum_eq

theorem loop_one {b : ℕ → ℝ} {K : ℝ} (h : HasSum b K) (hK : K ≠ 0) (t : ℝ) :
    loop b K t 1 = (1/2 : ℂ) := by
  have hn : (K:ℂ) ≠ 0 := by exact_mod_cast hK
  simp [loop, response_one h, div_self hn, CascadeGain.dc_attains_half]

private theorem returnNorm_half {F : ℂ → ℂ} (h : ∀ x : ℂ, ‖x‖ = 1 → ‖F x‖ ≤ 1/2)
    (h1 : F 1 = (1/2 : ℂ)) : returnNorm F = 1/2 := by
  have mem : (1/2 : ℝ) ∈ (fun x => ‖F x‖) '' Metric.sphere (0:ℂ) 1 := by
    refine ⟨1, by simp, ?_⟩
    change ‖F 1‖ = 1/2
    rw [h1]; norm_num [norm_div]
  have ub : ∀ y ∈ (fun x => ‖F x‖) '' Metric.sphere (0:ℂ) 1, y ≤ 1/2 := by
    rintro _ ⟨x, hx, rfl⟩; exact h x (by simpa using hx)
  exact le_antisymm (csSup_le ⟨_,mem⟩ ub) (le_csSup ⟨_,ub⟩ mem)

/-- DC normalization and a one-sign impulse produce the same half-norm for
any order or any time constants. -/
theorem positive_return_bound {b : ℕ → ℝ} {K : ℝ} (hb : ∀ i, 0 ≤ b i)
    (hmass : HasSum b K) (hK : 0 < K) {x : ℂ} (hx : ‖x‖ = 1) :
    ‖loop b K 0 x‖ ≤ 1/2 := by
  have hnorm : HasSum (fun i : ℕ => ‖(b i : ℂ) * x ^ i‖) K := by
    simpa [norm_mul, norm_pow, hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _)] using hmass
  have hplant : ‖response b x‖ ≤ K := by
    simpa only [response, hnorm.tsum_eq] using norm_tsum_le_tsum_norm hnorm.summable
  have hscaled : ‖response b x / (K:ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
    exact (div_le_one hK).mpr hplant
  apply CascadeGain.half_gain (C := 0) hx (by norm_num) (by norm_num)
  nlinarith [sq_le_sq' (show -(1:ℝ) ≤ ‖response b x / (K:ℂ)‖ by linarith [norm_nonneg (response b x / (K:ℂ))]) hscaled]

theorem positive_return_exact_half {b : ℕ → ℝ} {K : ℝ} (hb : ∀ i, 0 ≤ b i)
    (hmass : HasSum b K) (hK : 0 < K) : returnNorm (loop b K 0) = 1/2 :=
  returnNorm_half (fun _ hx => positive_return_bound hb hmass hK hx) (loop_one hmass hK.ne' 0)

/-- Signed response theorem allows any computable upper bounds on the two
absolute moments (including upper estimates from the continuous impulse). -/
theorem signed_return_bound {b : ℕ → ℝ} {K L M t : ℝ} (hmass : HasSum b K) (hK : K ≠ 0)
    (hb : Summable (fun i => |b i|)) (hm : Summable (fun i : ℕ => (i:ℝ)^2*|b i|))
    (hL : (∑' i, |b i|) ≤ L) (hM : (∑' i : ℕ, (i:ℝ)^2*|b i|) ≤ M)
    (ht : 16 * Real.sqrt (L*M/K^2) ≤ t) {x : ℂ} (hx : ‖x‖=1) :
    ‖loop b K t x‖ ≤ 1/2 := by
  have ha0 : 0 ≤ ∑' i, |b i| := tsum_nonneg fun _ => abs_nonneg _
  have hm0 : 0 ≤ ∑' i : ℕ, (i:ℝ)^2*|b i| := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hLM := mul_le_mul hL hM hm0 (ha0.trans hL)
  have hp := CascadeMoment.signed_moment_majorant b hb hm hx
  change ‖response b x‖^2 ≤ _ at hp
  rw [hmass.tsum_eq] at hp
  have hsq : 0 < K^2 := sq_pos_of_ne_zero hK
  apply CascadeGain.half_gain (C := L*M/K^2) hx (div_nonneg (mul_nonneg (ha0.trans hL) (hm0.trans hM)) hsq.le) ht
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (div_le_iff₀ hsq).mpr
  calc
    _ ≤ K^2 + L*M*‖1-x‖^2 := hp.trans (add_le_add_left (mul_le_mul_of_nonneg_right hLM (sq_nonneg _)) _)
    _ = _ := by field_simp [hK]

theorem signed_return_exact_half {b : ℕ → ℝ} {K L M t : ℝ} (hmass : HasSum b K) (hK : K ≠ 0)
    (hb : Summable (fun i => |b i|)) (hm : Summable (fun i : ℕ => (i:ℝ)^2*|b i|))
    (hL : (∑' i, |b i|) ≤ L) (hM : (∑' i : ℕ, (i:ℝ)^2*|b i|) ≤ M)
    (ht : 16 * Real.sqrt (L*M/K^2) ≤ t) : returnNorm (loop b K t) = 1/2 :=
  returnNorm_half (fun _ hx => signed_return_bound hmass hK hb hm hL hM ht hx) (loop_one hmass hK t)

/-- At the shared summing junction, the half-gain gives exact equilibrium tracking. -/
theorem tracks_constant {y r : ℂ} (h : y = (1/2 : ℂ)*(r+y)) : y = r := by
  linear_combination 2*h

/-- Exact tracking forces the half return at DC, so any uniform bound on the
same return must be at least one half. -/
theorem tracking_lower_bound (F : ℂ → ℂ) {q : ℝ}
    (htrack : (1:ℂ) = F 1*(1+1)) (hbound : ∀ x : ℂ, ‖x‖ = 1 → ‖F x‖ ≤ q) :
    1/2 ≤ q := by
  have he : F 1 = (1/2:ℂ) := by linear_combination -(1/2:ℂ)*htrack
  have h := hbound 1 (by simp)
  rw [he] at h
  norm_num [norm_div] at h ⊢
  exact h

/-- Unreduced forward-shift polynomials of the nominal predictor. Both use the
same three-step clearing factor, including the zero of the numerator at zero. -/
def controllerDen (t : ℝ) : ℂ[X] := C (26 + (t:ℂ))*X^3 - C (21 + (t:ℂ))*X^2 + C 2*X + 1
def controllerNum : ℂ[X] := C 6*X^3 - X^2 - X

private theorem controllerDen_eval (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (controllerDen t).eval z = z^3 * CascadeGain.den t z⁻¹ := by
  simp only [controllerDen, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
    CascadeGain.den, CascadeGain.baseDen]
  field_simp [hz]; ring

private theorem controllerNum_eval {z : ℂ} (hz : z ≠ 0) :
    controllerNum.eval z = z^3 * CascadeGain.num z⁻¹ := by
  simp only [controllerNum, eval_sub, eval_mul, eval_pow, eval_X, eval_C, CascadeGain.num]
  field_simp [hz]

theorem controller_schur {t : ℝ} (ht : 0 ≤ t) : Article15.SchurStable (controllerDen t) := by
  intro z hz
  by_contra! h
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at h
  have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  rw [controllerDen_eval t hz0] at hz
  exact (mul_ne_zero (pow_ne_zero _ hz0) (CascadeGain.den_ne_zero hinv ht)) hz

private theorem controller_degree {t : ℝ} (ht : 0 ≤ t) : (controllerDen t).natDegree = 3 := by
  unfold controllerDen
  compute_degree!
  simpa using (show (26:ℝ)+t ≠ 0 by linarith)

private theorem controllerNum_degree : controllerNum.natDegree ≤ 3 := by
  unfold controllerNum
  compute_degree!

/-- For *any* unreduced proper plant polynomials, if the denominator is Schur
and the physical rational response on the circle is that of the held weights,
this is the actual cleared closed characteristic for every register length,
including length zero. No nominal/plant product Schur hypothesis is required. -/
theorem all_delays_schur (p n : ℂ[X]) (hp : Article15.SchurStable p)
    (hproper : n.natDegree ≤ p.natDegree) {b : ℕ → ℝ} {K t : ℝ} (ht : 0 ≤ t)
    (hplant : ∀ z : ℂ, ‖z‖ = 1 → n.eval z / p.eval z = response b z⁻¹ / (K:ℂ))
    (hbound : ∀ x : ℂ, ‖x‖ = 1 → ‖loop b K t x‖ ≤ 1/2) (d : ℕ) :
    Article15.SchurStable (Article15.closurePolynomial (p*controllerDen t) (n*controllerNum) d) := by
  have hp0 := C2.GeneralBoundary.boundaryFree_ne_zero (C2.GeneralBoundary.boundaryFree_of_schur hp)
  have hd0 := C2.GeneralBoundary.boundaryFree_ne_zero (C2.GeneralBoundary.boundaryFree_of_schur (controller_schur ht))
  have hopen : Article15.SchurStable (p*controllerDen t) := by
    intro z hz
    rw [eval_mul] at hz
    exact (mul_eq_zero.mp hz).elim (hp z) (controller_schur ht z)
  have hdeg : (n*controllerNum).natDegree ≤ (p*controllerDen t).natDegree := by
    rw [natDegree_mul hp0 hd0]
    exact natDegree_mul_le.trans (add_le_add hproper ((controller_degree ht).symm ▸ controllerNum_degree))
  apply (Article15.reduced_inverse_of_transfer_bound hopen hdeg (show (1/2:ℝ)<1 by norm_num) ?_ d).1
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hi : ‖z⁻¹‖=1 := by simp [hz]
  rw [eval_mul, eval_mul, controllerDen_eval t hz0, controllerNum_eval hz0]
  have e : (n.eval z * (z^3 * CascadeGain.num z⁻¹))/(p.eval z * (z^3 * CascadeGain.den t z⁻¹)) =
      (n.eval z / p.eval z) * CascadeGain.num z⁻¹ / CascadeGain.den t z⁻¹ := by
    rw [show n.eval z * (z^3 * CascadeGain.num z⁻¹) = (n.eval z * CascadeGain.num z⁻¹) * z^3 by ring,
        show p.eval z * (z^3 * CascadeGain.den t z⁻¹) = (p.eval z * CascadeGain.den t z⁻¹) * z^3 by ring,
        mul_div_mul_right _ _ (pow_ne_zero _ hz0)]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [e, hplant z hz]
  exact hbound z⁻¹ hi

open Set MeasureTheory

/-- The signed synthesis with continuous-time input hypotheses: the same tuning
works for all sampling phases, with no discrete moment assumptions to supply. -/
theorem continuous_signed_synthesis {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ici 0))
    (hm : IntegrableOn (fun s => (1+s/H)^2 * |g s|) (Ici 0))
    (hK : (∫ s in Ici 0, g s) ≠ 0) :
    let K := ∫ s in Ici 0, g s
    let L := ∫ s in Ici 0, |g s|
    let M := ∫ s in Ici 0, (1+s/H)^2 * |g s|
    let t := 16 * Real.sqrt (L*M/K^2)
    (∀ x : ℂ, ‖x‖ = 1 → ‖loop (CascadeHeld.coeff g H θ) K t x‖ ≤ 1/2) ∧
      returnNorm (loop (CascadeHeld.coeff g H θ) K t) = 1/2 := by
  obtain ⟨hl, hL⟩ := CascadeHeld.abs_mass_bound hH hθ g hg
  obtain ⟨hm', hM⟩ := CascadeHeld.second_moment_bound hH hθ g hg hm
  have hmass := CascadeHeld.coeff_hasSum hH hθ g hg
  exact ⟨fun _ hx => signed_return_bound hmass hK hl hm' hL hM le_rfl hx,
    signed_return_exact_half hmass hK hl hm' hL hM le_rfl⟩

/-- Any integrable nonnegative continuous-time impulse response of positive
mass gives the exact return supremum in every phase with the fixed tuning. -/
theorem continuous_positive_synthesis {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ici 0)) (hpos : ∀ s ∈ Ici 0, 0 ≤ g s)
    (hK : 0 < ∫ s in Ici 0, g s) :
    let K := ∫ s in Ici 0, g s
    (∀ x : ℂ, ‖x‖ = 1 → ‖loop (CascadeHeld.coeff g H θ) K 0 x‖ ≤ 1/2) ∧
      returnNorm (loop (CascadeHeld.coeff g H θ) K 0) = 1/2 := by
  have hmass := CascadeHeld.coeff_hasSum hH hθ g hg
  have hpos' := CascadeHeld.coeff_nonneg hH hθ g hpos
  exact ⟨fun _ hx => positive_return_bound hpos' hmass hK hx,
    positive_return_exact_half hpos' hmass hK⟩

/-- Starting with the list of positive time constants constructs the physical
cascade impulse density and its phase taps. No impulse hypotheses remain. -/
theorem cascade_fixed_tuning {T H θ K : ℝ} (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (hK : 0 < K) (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) :
    let b := CascadeHeld.coeff (fun s => K * CascadeHeld.cascadeImpulse T tail s) H θ
    (∀ x : ℂ, ‖x‖ = 1 → ‖loop b K 0 x‖ ≤ 1/2) ∧ returnNorm (loop b K 0) = 1/2 := by
  obtain ⟨hi,hm,hp,_⟩ := CascadeHeld.cascade_density hT tail hTail
  have hmass : (∫ s in Ici 0, K * CascadeHeld.cascadeImpulse T tail s) = K := by
    rw [integral_const_mul, integral_Ici_eq_integral_Ioi, hm, mul_one]
  have he := continuous_positive_synthesis hH hθ (fun s => K * CascadeHeld.cascadeImpulse T tail s)
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi).const_mul K)
    (fun s hs => mul_nonneg hK.le (hp s hs)) (hmass.symm ▸ hK)
  dsimp only at he
  rwa [hmass] at he

/-- The state estimate on the actual retained delay-line matrix. The two
model-specific obligations are stability of the opened state matrix and the
identity between its phase transfer and this predictor's held-impulse return. -/
theorem retained_exponential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ) (hA : Article15.SchurStable A.charpoly)
    {b : ℕ → ℝ} {K t : ℝ}
    (hreturn : ∀ z : ℂ, ‖z‖ = 1 →
      (Article15.phaseNumerator A B C D).eval z / A.charpoly.eval z = loop b K t z⁻¹)
    (hbound : ∀ x : ℂ, ‖x‖ = 1 → ‖loop b K t x‖ ≤ 1/2) (d : ℕ) :
    let T := Article15.retainedClosure A B C D d
    ∃ V ρ : ℝ, 0 < V ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (x : ι ⊕ Fin (d+1) → ℂ) (k : ℕ) (i : ι ⊕ Fin (d+1)),
        ‖((T^k).mulVec x) i‖ ≤ V*ρ^k*‖x‖ := by
  apply Article15.state_exponential_of_charpoly_schur
  apply Article15.retainedClosure_schur_of_small_gain _ _ _ _ hA (show (1/2:ℝ)<1 by norm_num)
  intro z hz
  rw [hreturn z hz]
  exact hbound z⁻¹ (by simp [hz])

end
end Joint.CascadeFeedback
end CombinedSource32

/-! Source module Joint.Common -/
section CombinedSource33

/-! The common phase-gain theorem, including static closure and arbitrary
complementary dynamics, and the eigenvalue inclusion form of the rate limit. -/
noncomputable section
namespace Joint.Common
open Article15 Matrix Polynomial Filter
open scoped Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Characteristic polynomial under scalar static state feedback. This
polynomial identity is valid also at the open-loop eigenvalues. -/
theorem rankOne_charpoly (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (t : ℂ) :
    (A + t • (B * C)).charpoly =
      A.charpoly - Polynomial.C t * phaseNumerator A B C 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOf_isRoot A.charpoly_monic.ne_zero).infinite_compl.mono
  intro z hz
  have hp : (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := by
    rwa [← charpoly_eval]
  let P := z • (1 : Matrix ι ι ℂ) - A
  letI := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hp)
  let T : Matrix Unit Unit ℂ := Matrix.of fun _ _ => t
  have hBT : B * T * C = t • (B * C) := by
    have h : B * T = t • B := by
      ext i j
      simp [T, Matrix.mul_apply, mul_comm]
    rw [h, Matrix.smul_mul]
  have hsub : z • 1 - (A + t • (B * C)) = P - B * T * C := by
    rw [hBT]
    dsimp [P]
    abel
  change (A + t • (B * C)).charpoly.eval z = _
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    charpoly_eval, phaseNumerator_eval, Matrix.zero_apply, zero_mul, zero_add]
  rw [hsub, feedback_determinant, Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (1 - C * P⁻¹ * B * T)]
  change P.det * (1 - (C * P⁻¹ * B * T) () ()) =
    P.det - t * (C * P.adjugate * B) () ()
  have hlast : (C * P⁻¹ * B * T) () () = (C * P⁻¹ * B) () () * t := by
    simp [T, Matrix.mul_apply]
  rw [hlast]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  change P.det ≠ 0 at hp
  field_simp [hp]


/-- The coefficient at the open-state dimension is the physical feedthrough,
even for an empty open state. -/
theorem phaseNumerator_coeff_dimension (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) :
    (phaseNumerator A B C D).coeff (Fintype.card ι) = D () () := by
  have hm (M : Matrix ι ι ℂ) : M.charpoly.coeff (Fintype.card ι) = 1 := by
    rw [← M.charpoly_natDegree_eq_dim, Polynomial.coeff_natDegree, M.charpoly_monic.leadingCoeff]
  have h := congrArg (fun p : ℂ[X] => p.coeff (Fintype.card ι))
    (rankOne_charpoly A B C 1)
  simp only [one_smul, Polynomial.C_1, one_mul, coeff_sub, hm] at h
  have hz : (phaseNumerator A B C 0).coeff (Fintype.card ι) = 0 := by
    linear_combination h
  have he : phaseNumerator A B C D =
      Polynomial.C (D () ()) * A.charpoly + phaseNumerator A B C 0 := by
    simp [phaseNumerator]
  rw [he, coeff_add, coeff_C_mul, hm, hz, mul_one, add_zero]

/-- Unit-circle strict gain forces solvability of instantaneous feedback. We
rotate and scale the return by the inverse of its feedthrough: a feedthrough
of modulus at least one would then cancel the degree that Rouché preserves. -/
theorem feedthrough_norm_lt_one (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ) :
    ‖D () ()‖ < 1 := by
  by_contra! h
  have hd : D () () ≠ 0 := by intro e; rw [e, norm_zero] at h; linarith
  have hi : ‖(D () ())⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h
  let n := phaseNumerator A B C D
  let q := A.charpoly - Polynomial.C (D () ())⁻¹ * n
  have hh : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(Polynomial.C (D () ())⁻¹ * n).eval z / A.charpoly.eval z‖ ≤ μ := by
    intro z hz
    rw [eval_mul, eval_C, mul_div_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (hb z hz)
  have hn := phaseNumerator_natDegree_le A B C D
  have hdeg : (Polynomial.C (D () ())⁻¹ * n).natDegree ≤ A.charpoly.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero hd)]
    exact hn
  obtain ⟨hs, he⟩ := reduced_inverse_of_transfer_bound hp hdeg hμ hh 0
  have hsq : SchurStable q := by simpa [closurePolynomial, q] using hs
  have heq : q.natDegree = Fintype.card ι := by
    simpa [q, closurePolynomial] using he
  have hq : q ≠ 0 := C2.GeneralBoundary.boundaryFree_ne_zero
    (C2.GeneralBoundary.boundaryFree_of_schur hsq)
  have hc : q.coeff (Fintype.card ι) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq
  apply hc
  change (A.charpoly - Polynomial.C (D () ())⁻¹ * n).coeff _ = 0
  have hm : A.charpoly.coeff (Fintype.card ι) = 1 := by
    rw [← A.charpoly_natDegree_eq_dim, coeff_natDegree, A.charpoly_monic.leadingCoeff]
  rw [coeff_sub, coeff_C_mul, hm, phaseNumerator_coeff_dimension, inv_mul_cancel₀ hd, sub_self]

/-- State matrix of the direct algebraic feedback after solving for its scalar input. -/
def staticClosure (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) : Matrix ι ι ℂ :=
  A + (1 - D () ())⁻¹ • (B * C)

theorem staticClosure_charpoly (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hd : 1 - D () () ≠ 0) :
    (staticClosure A B C D).charpoly =
      Polynomial.C (1 - D () ())⁻¹ * (A.charpoly - phaseNumerator A B C D) := by
  rw [staticClosure, rankOne_charpoly]
  have he : phaseNumerator A B C D =
      Polynomial.C (D () ()) * A.charpoly + phaseNumerator A B C 0 := by
    simp [phaseNumerator]
  rw [he]
  have h : Polynomial.C (1 - D () ())⁻¹ * (1 - Polynomial.C (D () ())) = (1 : ℂ[X]) := by
    rw [← Polynomial.C_1, ← map_sub, ← map_mul, inv_mul_cancel₀ hd, Polynomial.C_1]
  linear_combination -A.charpoly * h

theorem staticClosure_schur (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ) :
    SchurStable (staticClosure A B C D).charpoly := by
  have hD := feedthrough_norm_lt_one A B C D hp hμ hb
  have hd : 1 - D () () ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hD
    simp at hD
  have hs := (reduced_inverse_of_transfer_bound hp
    (phaseNumerator_natDegree_le A B C D) hμ hb 0).1
  simp only [closurePolynomial, pow_zero, one_mul] at hs
  intro z hz
  rw [staticClosure_charpoly A B C D hd, eval_mul, eval_C] at hz
  exact hs z ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hd))

/-- The index type follows the actual number of delay cells, including zero. -/
def StateIndex (ι : Type*) : ℕ → Type _
  | 0 => ι
  | ν + 1 => ι ⊕ Fin (ν + 1)

instance (ν : ℕ) : Fintype (StateIndex ι ν) := by cases ν <;> simp [StateIndex] <;> infer_instance
instance (ν : ℕ) : DecidableEq (StateIndex ι ν) := by cases ν <;> simp [StateIndex] <;> infer_instance

def phaseClosure (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) :
    (ν : ℕ) → Matrix (StateIndex ι ν) (StateIndex ι ν) ℂ
  | 0 => staticClosure A B C D
  | ν + 1 => retainedClosure A B C D ν

/-- Internal exponential stability including the zero-delay case. -/
theorem phaseClosure_schur (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (ν : ℕ) : SchurStable (phaseClosure A B C D ν).charpoly := by
  cases ν with
  | zero => exact staticClosure_schur A B C D hp hμ hb
  | succ ν => exact retainedClosure_schur_of_small_gain A B C D hp hμ hb ν

def ExponentiallyStable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) : Prop :=
  ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ (x : κ → ℂ) (k : ℕ) (i : κ),
    ‖((M ^ k) *ᵥ x) i‖ ≤ K * q ^ k * ‖x‖

theorem phaseClosure_exponentiallyStable (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (ν : ℕ) : ExponentiallyStable (phaseClosure A B C D ν) :=
  state_exponential_of_charpoly_schur _ (phaseClosure_schur A B C D hp hμ hb ν)

/-- Schur stability of the complementary block is both necessary and sufficient.
The characteristic product assumption is discharged below for both block orders. -/
theorem complementary_iff_of_charpoly {κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (R : Matrix ι ι ℂ) (E : Matrix κ κ ℂ) (F : Matrix σ σ ℂ)
    (hR : SchurStable R.charpoly) (hF : F.charpoly = R.charpoly * E.charpoly) :
    ExponentiallyStable F ↔ SchurStable E.charpoly := by
  change (∃ _ _ : ℝ, _) ↔ _
  rw [← charpoly_schur_iff_state_exponential, hF]
  constructor
  · intro hs z hz
    apply hs z
    simp [eval_mul, hz]
  · intro hs z hz
    rw [eval_mul] at hz
    exact (mul_eq_zero.mp hz).elim (hR z) (hs z)

theorem triangular_complementary_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Matrix ι ι ℂ) (E : Matrix κ κ ℂ)
    (L : Matrix κ ι ℂ) (U : Matrix ι κ ℂ) (hR : SchurStable R.charpoly) :
    (ExponentiallyStable (Matrix.fromBlocks R 0 L E) ↔ SchurStable E.charpoly) ∧
    (ExponentiallyStable (Matrix.fromBlocks R U 0 E) ↔ SchurStable E.charpoly) :=
  ⟨complementary_iff_of_charpoly R E _ hR (Matrix.charpoly_fromBlocks_zero₁₂ ..),
   complementary_iff_of_charpoly R E _ hR (Matrix.charpoly_fromBlocks_zero₂₁ ..)⟩

/-- Any Schur family retaining the retained eigenvalues has the same limit,
independently of its state dimension or the remaining eigenvalues. -/
theorem full_spectralRadius_tendsto_one {κ : ℕ → Type*}
    [∀ ν, Fintype (κ ν)] [∀ ν, DecidableEq (κ ν)]
    (F : (ν : ℕ) → Matrix (κ ν) (κ ν) ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (s : ℕ) (n : ℂ[X]) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) (hF : ∀ ν, SchurStable (F ν).charpoly)
    (hinc : ∀ ν, spectrum ℂ (retainedClosure A B C D ν) ⊆ spectrum ℂ (F ν)) :
    Tendsto (fun ν => (spectralRadius ℂ (F ν)).toReal) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (retainedClosure_spectralRadius_tendsto_one A B C D hp hμ hb s n hnum hn)
    tendsto_const_nhds
  · intro ν
    apply ENNReal.toReal_mono
    · rw [spectralRadius_eq_rootRadius]
      exact ENNReal.ofReal_ne_top
    · unfold spectralRadius
      apply iSup₂_le
      intro z hz
      exact le_iSup_of_le z (le_iSup_of_le (hinc ν hz) le_rfl)
  · intro ν
    change (spectralRadius ℂ (F ν)).toReal ≤ 1
    rw [spectralRadius_eq_rootRadius, ENNReal.toReal_ofReal (rootRadius_nonneg _)]
    exact (rootRadius_lt_one (hF ν)).le

/-- Existence and uniqueness of the returning signal for instantaneous closure. -/
theorem static_return_iff (d b v : ℂ) (hd : 1 - d ≠ 0) :
    v = b + d * v ↔ v = (1 - d)⁻¹ * b := by
  constructor
  · intro h
    apply (mul_left_cancel₀ hd)
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    linear_combination h
  · intro h
    rw [h]
    field_simp [hd]
    ring

/-- The state update obtained by substituting the solved scalar return. -/
theorem staticClosure_mulVec (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (x : ι → ℂ) :
    staticClosure A B C D *ᵥ x =
      A *ᵥ x + B *ᵥ ((1 - D () ())⁻¹ • (C *ᵥ x)) := by
  rw [staticClosure, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]

/-- Theorem 2.1, uniformly in the chosen phase and for every literal integer
delay. A common upper bound is the finite-phase maximum in the paper. -/
theorem common_delay {J κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : J → Matrix Unit ι ℂ)
    (D : J → Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1) (hg : ∀ j (z : ℂ), ‖z‖ = 1 →
      ‖(phaseNumerator A B (C j) (D j)).eval z / A.charpoly.eval z‖ ≤ μ)
    (j : J) (ν : ℕ) (E : Matrix κ κ ℂ) (L : Matrix κ (StateIndex ι ν) ℂ)
    (U : Matrix (StateIndex ι ν) κ ℂ) :
    let R := phaseClosure A B (C j) (D j) ν
    ExponentiallyStable R ∧
      (ExponentiallyStable (Matrix.fromBlocks R 0 L E) ↔ SchurStable E.charpoly) ∧
      (ExponentiallyStable (Matrix.fromBlocks R U 0 E) ↔ SchurStable E.charpoly) :=
  ⟨phaseClosure_exponentiallyStable A B (C j) (D j) hp hμ (hg j) ν,
    triangular_complementary_iff _ _ L U (phaseClosure_schur A B (C j) (D j) hp hμ (hg j) ν)⟩

/-- Lemma 2.2 at its actual delay index; no small-gain assumption is needed
for the finite-delay lower bound. -/
theorem common_root_lower_bound (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (s ν : ℕ) (n : ℂ[X]) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) (hν : s < ν) :
    ‖n.coeff 0‖ ^ (((A.charpoly.natDegree + (ν - s) : ℕ) : ℝ)⁻¹) ≤
      (spectralRadius ℂ (phaseClosure A B C D ν)).toReal := by
  cases ν with
  | zero => omega
  | succ ν => exact retainedClosure_spectralRadius_lower_bound A B C D s ν n hnum hn hν

theorem common_root_limit (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (s : ℕ) (n : ℂ[X]) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) :
    Tendsto (fun ν => (spectralRadius ℂ (phaseClosure A B C D ν)).toReal) atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp
    (retainedClosure_spectralRadius_tendsto_one A B C D hp hμ hb s n hnum hn)

theorem common_full_root_limit {κ : ℕ → Type*}
    [∀ ν, Fintype (κ ν)] [∀ ν, DecidableEq (κ ν)]
    (F : (ν : ℕ) → Matrix (κ ν) (κ ν) ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : Matrix Unit ι ℂ)
    (D : Matrix Unit Unit ℂ)
    (hp : SchurStable A.charpoly) {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (s : ℕ) (n : ℂ[X]) (hnum : phaseNumerator A B C D = X ^ s * n)
    (hn : n.coeff 0 ≠ 0) (hF : ∀ ν, SchurStable (F ν).charpoly)
    (hinc : ∀ ν, spectrum ℂ (phaseClosure A B C D ν) ⊆ spectrum ℂ (F ν)) :
    Tendsto (fun ν => (spectralRadius ℂ (F ν)).toReal) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact full_spectralRadius_tendsto_one (fun ν => F (ν+1)) A B C D hp hμ hb s n hnum hn
    (fun ν => hF (ν+1)) (fun ν => hinc (ν+1))

end Joint.Common
end
end CombinedSource33

/-! Source module Joint.CascadeCircuit -/
section CombinedSource34

/-! Literal four-register realization of the first-order nominal predictor.
The gain q = 1/(26+t) keeps the update polynomial in one scalar. -/
noncomputable section
namespace Joint.CascadeCircuit
open Matrix Polynomial
open scoped Matrix Polynomial

def state (q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2+3*q, -3*q, 1/2-7*q, q;
     1, 0, 0, 0;
     3*q, -3*q, 1-7*q, q;
     1-3*q, 3*q-1, 7*q-1, -q]

def input (q : ℂ) : Matrix (Fin 4) Unit ℂ := Matrix.replicateCol Unit ![3*q,0,3*q,1-3*q]
def command (q : ℂ) : Matrix Unit (Fin 4) ℂ := Matrix.replicateRow Unit ![6*q,-6*q,1-14*q,2*q]
def direct (q : ℂ) : Matrix Unit Unit ℂ := Matrix.of (fun _ _ => 6*q)

/-- Exactly one physical model state f and three literal one-period memories:
the previous fast output, slow prediction, and summing-junction input. -/
theorem one_frame (q f fp sp wp v : ℂ) :
    let y := q * (3*(v+f-fp)+wp)+(1-7*q)*sp
    let u := 2*y-sp
    let w := v+f-fp-y
    (state q).mulVec ![f,fp,sp,wp] + (input q).mulVec (fun _ => v) =
      ![(f+u)/2,f,y,w] ∧
    ((command q).mulVec ![f,fp,sp,wp] + (direct q).mulVec (fun _ => v)) () = u := by
  dsimp only
  constructor
  · ext i
    fin_cases i <;> simp [state,input,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  · simp [command,direct,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; ring

private def minor3 (M : Matrix (Fin 4) (Fin 4) ℂ) (i j k : Fin 4) : ℂ :=
  M 0 i*M 2 j*M 3 k - M 0 i*M 2 k*M 3 j -
  M 0 j*M 2 i*M 3 k + M 0 j*M 2 k*M 3 i +
  M 0 k*M 2 i*M 3 j - M 0 k*M 2 j*M 3 i

private theorem expand (M : Matrix (Fin 4) (Fin 4) ℂ) (h2 : M 1 2 = 0) (h3 : M 1 3 = 0) :
    M.det = -M 1 0 * minor3 M 1 2 3 + M 1 1 * minor3 M 0 2 3 := by
  rw [Matrix.det_succ_row M 1]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  change ((-1:ℂ)^1*M 1 0 * minor3 M 1 2 3 +
    ((-1:ℂ)^2*M 1 1 * minor3 M 0 2 3 +
    ((-1:ℂ)^3*M 1 2*minor3 M 0 1 3 + (-1:ℂ)^4*M 1 3*minor3 M 0 1 2))) = _
  rw [h2,h3]
  ring

private def den (q z : ℂ) := z^3-(1-5*q)*z^2+2*q*z+q
private def num (q z : ℂ) := q*(6*z^3-z^2-z)

private theorem open_eval (q z : ℂ) :
    (state q).charpoly.eval z = (z-1/2)*den q z := by
  rw [Article15.charpoly_eval, expand]
  · simp [minor3,state,Matrix.one_apply,den]; ring
  · simp [state,Matrix.one_apply]
  · simp [state,Matrix.one_apply]

private theorem forced_pencil (q z : ℂ) :
    z • 1 - (state q + input q * command q) = Matrix.of (fun i j =>
      (if i=j then z else 0) - (state q i j + input q i () * command q () j)) := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply,h]

private theorem forced_eval (q z : ℂ) :
    (state q + input q * command q).charpoly.eval z =
      (z-1/2)*((1+6*q)*den q z-num q z) := by
  rw [Article15.charpoly_eval, forced_pencil, expand]
  · simp [minor3,state,input,command,den,num]; ring
  · simp [state,input,command]
  · simp [state,input,command]

private theorem command_eval (q z : ℂ) :
    (Article15.phaseNumerator (state q) (input q) (command q) (direct q)).eval z =
      (z-1/2)*num q z := by
  have hr := congrArg (Polynomial.eval z) (Joint.Common.rankOne_charpoly
    (state q) (input q) (command q) 1)
  simp only [one_smul, Polynomial.C_1, one_mul, Polynomial.eval_sub] at hr
  have hd : Article15.phaseNumerator (state q) (input q) (command q) (direct q) =
      Polynomial.C (6*q)*(state q).charpoly +
        Article15.phaseNumerator (state q) (input q) (command q) 0 := by
    simp [Article15.phaseNumerator,direct]
  rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, open_eval]
  rw [forced_eval, open_eval] at hr
  linear_combination hr

/-- Scalar solving the direct summing junction at the beginning of a hold. -/
def qGain (t : ℝ) : ℂ := (26+(t:ℂ))⁻¹

private theorem scale_ne {t : ℝ} (ht : 0 ≤ t) : (26+(t:ℂ)) ≠ 0 := by
  exact_mod_cast (show (26:ℝ)+t ≠ 0 by linarith)

/-- Four physical registers are retained. The stable pole 1/2 disappears
from the scalar transfer but is an actual closed nominal subsystem mode. -/
theorem state_charpoly {t : ℝ} (ht : 0 ≤ t) :
    (state (qGain t)).charpoly =
      (X-Polynomial.C (1/2 : ℂ))*(Polynomial.C (qGain t)*CascadeFeedback.controllerDen t) := by
  apply Polynomial.funext
  intro z
  rw [open_eval]
  simp only [CascadeFeedback.controllerDen, den, qGain, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  field_simp [scale_ne ht] <;> ring_nf <;> simp

/-- Unreduced numerator, including the same memory mode and direct term. -/
theorem command_numerator (t : ℝ) :
    Article15.phaseNumerator (state (qGain t)) (input (qGain t))
      (command (qGain t)) (direct (qGain t)) =
      (X-Polynomial.C (1/2 : ℂ))*(Polynomial.C (qGain t)*CascadeFeedback.controllerNum) := by
  apply Polynomial.funext
  intro z
  rw [command_eval]
  simp [CascadeFeedback.controllerNum,num]

/-- The complete opened nominal subsystem is Schur for every synthesis gain. -/
theorem state_schur {t : ℝ} (ht : 0 ≤ t) :
    Article15.SchurStable (state (qGain t)).charpoly := by
  intro z hz
  rw [state_charpoly ht] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
  rcases mul_eq_zero.mp hz with he|he
  · rw [sub_eq_zero.mp he]
    norm_num [norm_div]
  · exact CascadeFeedback.controller_schur ht z ((mul_eq_zero.mp he).resolve_left (inv_ne_zero (scale_ne ht)))

/-- The state-space update is exactly the update with the original slow
prediction obtained by solving its direct algebraic equation. -/
theorem physical_frame {t : ℝ} (ht : 0 ≤ t) (f fp sp wp v : ℂ) :
    let q := qGain t
    let y := (3*(v+f-fp)+wp+(19+(t:ℂ))*sp)/(26+(t:ℂ))
    let u := 2*y-sp
    let w := v+f-fp-y
    (state q).mulVec ![f,fp,sp,wp] + (input q).mulVec (fun _ => v) =
      ![(f+u)/2,f,y,w] ∧
    ((command q).mulVec ![f,fp,sp,wp] + (direct q).mulVec (fun _ => v)) () = u := by
  dsimp only
  have he : (3*(v+f-fp)+wp+(19+(t:ℂ))*sp)/(26+(t:ℂ)) =
      qGain t*(3*(v+f-fp)+wp)+(1-7*qGain t)*sp := by
    unfold qGain
    field_simp [scale_ne ht] <;> ring_nf <;> simp
  rw [he]
  exact one_frame _ _ _ _ _ _

/-- The measured physical command port of the independent four-register
circuit has the normalized return used by the synthesis theorem. -/
theorem normalized_transfer {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    let q := qGain t
    Article15.matrixTransfer (state q) (fun i => input q i ()) (command q ())
      (direct q () ()) z = CascadeGain.num z⁻¹ / CascadeGain.den t z⁻¹ := by
  dsimp only
  have hp : (state (qGain t)).charpoly.eval z ≠ 0 := by
    intro he
    have := state_schur ht z he
    linarith
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hf : z - (1/2 : ℂ) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hz
    norm_num [norm_div] at hz
  have hq : qGain t ≠ 0 := inv_ne_zero (scale_ne ht)
  have hn : CascadeFeedback.controllerNum.eval z = z^3*CascadeGain.num z⁻¹ := by
    simp only [CascadeFeedback.controllerNum,eval_sub,eval_mul,eval_C,eval_X,eval_pow,CascadeGain.num]
    field_simp [hz0]
  have hd : (CascadeFeedback.controllerDen t).eval z = z^3*CascadeGain.den t z⁻¹ := by
    simp only [CascadeFeedback.controllerDen,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_one,
      CascadeGain.den,CascadeGain.baseDen]
    field_simp [hz0]; ring
  rw [Article15.matrixTransfer_eq_phase_ratio _ _ _ _ _ hp, command_numerator, state_charpoly ht]
  simp only [eval_sub, eval_X,eval_C,eval_mul,hn,hd]
  rw [mul_div_mul_left _ _ hf, mul_div_mul_left _ _ hq, mul_div_mul_left _ _ (pow_ne_zero 3 hz0)]

end Joint.CascadeCircuit
end
end CombinedSource34

/-! Source module Joint.Phase -/
section CombinedSource35

/-! Shifted Euler–Frobenius numerators of the held integrator chain. -/
namespace Joint.Phase

open Polynomial
open scoped BigOperators
noncomputable section

/-- The normalized shifted Euler–Frobenius recurrence, including order zero. -/
def numerator : ℕ → ℝ → Polynomial ℝ
  | 0, _ => 1
  | n + 1, θ =>
    let p := numerator n θ
    C ((n : ℝ) + 1)⁻¹ *
      (X * p.derivative + C θ * p + X * (C ((n : ℝ) + 1 - θ) * p - X * p.derivative))

private theorem coeff_euler (p : Polynomial ℝ) (k : ℕ) :
    (X * p.derivative).coeff k = (k : ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp only [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

theorem coeff_zero_succ (n : ℕ) (θ : ℝ) :
    (numerator (n+1) θ).coeff 0 = ((n:ℝ)+1)⁻¹ * (θ * (numerator n θ).coeff 0) := by
  simp [numerator, coeff_C_mul, coeff_add, coeff_X_mul_zero]

theorem coeff_succ_succ (n k : ℕ) (θ : ℝ) :
    (numerator (n+1) θ).coeff (k+1) = ((n:ℝ)+1)⁻¹ *
      (((k:ℝ)+1+θ) * (numerator n θ).coeff (k+1) +
       ((n:ℝ)+1-(k:ℝ)-θ) * (numerator n θ).coeff k) := by
  simp only [numerator, coeff_C_mul, coeff_add, coeff_sub, coeff_euler, coeff_X_mul,
    coeff_derivative, Nat.cast_succ]
  ring

theorem coeff_above (n : ℕ) (θ : ℝ) (k : ℕ) (hk : n < k) :
    (numerator n θ).coeff k = 0 := by
  induction n generalizing k with
  | zero => simp [numerator, coeff_one, Nat.ne_of_gt hk]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [coeff_succ_succ, ih (k+1) (by omega), ih k (by omega)]; ring

theorem numerator_natDegree_le (n : ℕ) (θ : ℝ) : (numerator n θ).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr (coeff_above n θ)

theorem coeff_nonneg (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (k : ℕ) :
    0 ≤ (numerator n θ).coeff k := by
  induction n generalizing k with
  | zero => simp only [numerator, coeff_one]; split <;> norm_num
  | succ n ih =>
    cases k with
    | zero => rw [coeff_zero_succ]; exact mul_nonneg (by positivity) (mul_nonneg hθ (ih 0))
    | succ k =>
      by_cases hk : k ≤ n
      · have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
        rw [coeff_succ_succ]
        exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (ih _))
          (mul_nonneg (by linarith) (ih _)))
      · rw [coeff_above (n+1) θ (k+1) (by omega)]

theorem eval_one (n : ℕ) (θ : ℝ) : (numerator n θ).eval 1 = 1 := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    simp only [numerator, eval_mul, eval_add, eval_sub, eval_X, eval_C, ih, one_mul, mul_one]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_coeff (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.range (n+1), (numerator n θ).coeff k = 1 := by
  have h := eval_one n θ
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (numerator_natDegree_le n θ))] at h
  simpa using h

/-- Phase numerator evaluated in the unit-delay variable. -/
def atPhase (n : ℕ) (θ : ℝ) (s : ℂ) : ℂ :=
  (numerator n θ).eval₂ (algebraMap ℝ ℂ) s

theorem atPhase_norm_le (n : ℕ) {θ : ℝ} {s : ℂ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : ‖s‖ ≤ 1) :
    ‖atPhase n θ s‖ ≤ 1 := by
  unfold atPhase
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (numerator_natDegree_le n θ))]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n+1), (numerator n θ).coeff k := by
      apply Finset.sum_le_sum
      intro k _
      have hn := coeff_nonneg n hθ hθ' k
      rw [norm_mul, norm_pow]
      change ‖((numerator n θ).coeff k : ℂ)‖ * ‖s‖ ^ k ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn (pow_le_one₀ (norm_nonneg _) hs)
    _ = 1 := sum_coeff n θ

def den (n : ℕ) (q : ℝ) (s : ℂ) : ℂ := (1-s)^(n+1) + 2*q

def gain (n : ℕ) (θ q : ℝ) (s : ℂ) : ℂ := q * atPhase n θ s / den n q s

theorem den_lower (n : ℕ) {q : ℝ} {s : ℂ} (hq : 0 ≤ q) (hs : ‖s‖ ≤ 1) :
    2*q - 2^(n+1) ≤ ‖den n q s‖ := by
  have h1 : ‖(1:ℂ)-s‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show (1:ℝ)+‖s‖ ≤ 2 by linarith))
  have hp : ‖((1:ℂ)-s)^(n+1)‖ ≤ (2:ℝ)^(n+1) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 _
  have hh : ‖(2 * (q:ℂ))‖ ≤ ‖den n q s‖ + ‖(1-s)^(n+1)‖ := by
    calc
      _ = ‖den n q s - (1-s)^(n+1)‖ := by congr 1; unfold den; ring
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq] at hh
  norm_num at hh
  rw [norm_pow] at hp
  linarith

theorem scaled_phase_lt_den {n : ℕ} {θ q : ℝ} {s : ℂ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hq : (2:ℝ)^(n+1) < q) (hs : ‖s‖ ≤ 1) : ‖(q:ℂ)*atPhase n θ s‖ < ‖den n q s‖ := by
  have hq' : 0 ≤ q := le_trans (by positivity) hq.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq']
  exact lt_of_le_of_lt (mul_le_of_le_one_right hq' (atPhase_norm_le n hθ hθ' hs))
    (lt_of_lt_of_le (by linarith) (den_lower n hq' hs))

theorem gain_bound {n : ℕ} {θ q : ℝ} {s : ℂ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hq : (2:ℝ)^(n+1) < q) (hs : ‖s‖ ≤ 1) : ‖gain n θ q s‖ ≤ q/(2*q-2^(n+1)) := by
  have hq' : 0 ≤ q := le_trans (by positivity) hq.le
  have hp : 0 < 2*q-2^(n+1) := by linarith
  rw [gain, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq']
  exact div_le_div₀ hq' (mul_le_of_le_one_right hq' (atPhase_norm_le n hθ hθ' hs))
    hp (den_lower n hq' hs)
/-- Reversal in the declared order includes any leading zero coefficients. -/
def zNumerator (n : ℕ) (θ : ℝ) : Polynomial ℝ := reflect n (numerator n θ)

def zDen (n : ℕ) (q : ℝ) : Polynomial ℝ := (X-1)^(n+1) + C (2*q)*X^(n+1)

theorem eval_zNumerator (n : ℕ) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (zNumerator n θ).eval₂ (algebraMap ℝ ℂ) z = z^n * atPhase n θ z⁻¹ := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z⁻¹ n (numerator n θ) (numerator_natDegree_le n θ)
  simp only [invOf_eq_inv, inv_inv, inv_pow] at he
  unfold zNumerator at *
  unfold atPhase
  rw [← he]
  field_simp

theorem eval_zDen (n : ℕ) (q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (zDen n q).eval₂ (algebraMap ℝ ℂ) z = z^(n+1) * den n q z⁻¹ := by
  simp only [zDen, eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_pow, eval₂_one, eval₂_C,
    map_mul, map_ofNat, den]
  rw [mul_add, ← mul_pow]
  have hid : z*(1-z⁻¹) = z-1 := by field_simp
  simp [hid]; ring

theorem phase_num_lt_char {n : ℕ} {θ q : ℝ} {z : ℂ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hq : (2:ℝ)^(n+1) < q) (hZ : 1 ≤ ‖z‖) :
    ‖(q:ℂ)*z*(zNumerator n θ).eval₂ (algebraMap ℝ ℂ) z‖ <
      ‖(zDen n q).eval₂ (algebraMap ℝ ℂ) z‖ := by
  have hz : z ≠ 0 := by intro h; norm_num [h] at hZ
  have hs : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hZ
  rw [eval_zNumerator n θ hz, eval_zDen n q hz]
  have hid : (q:ℂ)*z*(z^n*atPhase n θ z⁻¹) = z^(n+1)*((q:ℂ)*atPhase n θ z⁻¹) := by ring
  rw [hid, norm_mul (z ^ (n + 1)), norm_mul (z ^ (n + 1))]
  exact mul_lt_mul_of_pos_left (scaled_phase_lt_den hθ hθ' hq hs) (norm_pos_iff.mpr (pow_ne_zero _ hz))

end
end Joint.Phase
end CombinedSource35

/-! Source module Joint.ChainSpectrum -/
section CombinedSource36

/-! Spectral consequences of the shifted chain numerators for every delay,
including delay zero, and composition with the sampled fast observer. -/
noncomputable section
namespace Joint.Chain
open Polynomial Matrix Article15

def chainClosed (n ν : ℕ) (θ q : ℝ) : Polynomial ℂ :=
  X^ν * (Phase.zDen n q).map (algebraMap ℝ ℂ) -
    C (q : ℂ) * X * (Phase.zNumerator n θ).map (algebraMap ℝ ℂ)

theorem chain_closed_schur {n : ℕ} (ν : ℕ) {θ q : ℝ} (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < q) :
    SchurStable (chainClosed n ν θ q) := by
  intro z hz
  by_contra! h
  have hb := Phase.phase_num_lt_char hθ hθ' hq h
  simp only [chainClosed, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_map] at hz
  have he := congrArg norm (sub_eq_zero.mp hz)
  rw [norm_mul (z^ν), norm_pow] at he
  have hle : 1 ≤ ‖z‖^ν := one_le_pow₀ h
  exact (not_lt_of_ge ((le_mul_of_one_le_left (norm_nonneg _) hle).trans he.le)) hb

theorem chain_open_schur {n : ℕ} {q : ℝ} (hq : (2:ℝ)^(n+1) < q) :
    SchurStable ((Phase.zDen n q).map (algebraMap ℝ ℂ)) := by
  intro z hz
  by_contra! h
  have hb := Phase.phase_num_lt_char (θ:=0) (by norm_num) (by norm_num) hq h
  rw [eval_map] at hz
  rw [hz, norm_zero] at hb
  exact (not_lt_of_ge (norm_nonneg _)) hb

theorem schur_error_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (hE : SchurStable E.charpoly) {m : ℕ} (hm : 0 < m) :
    SchurStable (E^m).charpoly := by
  intro z hz
  have hs := (mem_spectrum_iff_charpoly_eval (E^m) z).mpr hz
  rw [spectrum.map_pow_of_pos E hm] at hs
  obtain ⟨w, hw, rfl⟩ := hs
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (hE _ ((mem_spectrum_iff_charpoly_eval E w).mp hw)) hm.ne'

/-- The factor on the right of the manuscript's full characteristic identity.
No restriction on the observer-to-synchronized-state coupling is needed. -/
def chainFullFactors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (n m d ν : ℕ) (θ q : ℝ) : Polynomial ℂ :=
  (E^m).charpoly * (X^(d-ν) * chainClosed n ν θ q) * C ((1+2*(q:ℂ))⁻¹)

theorem chain_full_factors_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (hE : SchurStable E.charpoly) {n m : ℕ} (hm : 0 < m)
    (d ν : ℕ) {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < q) :
    SchurStable (chainFullFactors E n m d ν θ q) := by
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hR : (1:ℝ)+2*q ≠ 0 := by positivity
  have hC : (1:ℂ)+2*q ≠ 0 := by exact_mod_cast hR
  intro z hz
  simp only [chainFullFactors, eval_mul, eval_C] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · rcases mul_eq_zero.mp hz with hz | hz
    · exact schur_error_power E hE hm z hz
    · exact schur_X_pow_mul (chain_closed_schur ν hθ hθ' hq) (d-ν) z (by simpa using hz)
  · exact (inv_ne_zero hC hz).elim

/-- Taylor coefficient matrix for translation of a polynomial of degree < n. -/
def shiftMatrix (n : ℕ) (h : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((X+C h : Polynomial ℂ)^j.val).coeff i.val

theorem shiftMatrix_charpoly (n : ℕ) (h : ℂ) :
    (shiftMatrix n h).charpoly = (X-1)^n := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp [shiftMatrix, coeff_X_add_C_pow]
  · intro i j hij
    change j.val < i.val at hij
    simp [shiftMatrix, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hij]

end Joint.Chain
end
end CombinedSource36

/-! Source module Joint.GainConverse -/
section CombinedSource37

/-! A weak frequency-domain condition forced by stability at arbitrarily
large integer delays.  The proof reflects each stable closed polynomial
across the unit circle at a point outside the disk and passes to a limit. -/
noncomputable section
namespace Joint.GainConverse

open Article15 Polynomial Filter
open scoped Topology ComplexConjugate

private theorem reflected_factor {z r : ℂ} (hz : 1 < ‖z‖) (hr : ‖r‖ < 1) :
    ‖z‖ * ‖(conj z)⁻¹ - r‖ ≤ ‖z - r‖ := by
  have hzn : conj z ≠ 0 := by
    intro he
    have := congrArg norm he
    simp at this
    norm_num [this] at hz
  rw [← Complex.norm_conj z, ← norm_mul, mul_sub, mul_inv_cancel₀ hzn]
  have hid : ‖z - r‖^2 - ‖1 - conj z * r‖^2 =
      (‖z‖^2-1)*(1-‖r‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_one, map_mul, Complex.conj_conj, one_mul]
    ring
  have hp := mul_nonneg (show 0 ≤ ‖z‖^2 - 1 by nlinarith [norm_nonneg z])
    (show 0 ≤ 1 - ‖r‖^2 by nlinarith [norm_nonneg r])
  nlinarith [norm_nonneg (1 - conj z * r), norm_nonneg (z - r)]

private theorem reflected_prod (S : Multiset ℂ) {z : ℂ} (hz : 1 < ‖z‖)
    (hS : ∀ r ∈ S, ‖r‖ < 1) :
    ‖z‖^S.card * ‖(S.map fun r => (conj z)⁻¹ - r).prod‖ ≤
      ‖(S.map fun r => z-r).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hr := reflected_factor hz (hS r (Multiset.mem_cons_self _ _))
    have ht := ih (fun a ha => hS a (Multiset.mem_cons_of_mem ha))
    calc
      _ = (‖z‖ * ‖(conj z)⁻¹-r‖) * (‖z‖^s.card * ‖(s.map fun r => (conj z)⁻¹-r).prod‖) := by ring
      _ ≤ _ := mul_le_mul hr ht (by positivity) (norm_nonneg _)

/-- Reflection inequality for the complete (uncancelled) Schur polynomial. -/
theorem schur_reflection {F : ℂ[X]} (hs : SchurStable F) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖z‖^F.natDegree * ‖F.eval (conj z)⁻¹‖ ≤ ‖F.eval z‖ := by
  have hsplit : Splits (RingHom.id ℂ) F := IsAlgClosed.splits_codomain F
  have hcard := natDegree_eq_card_roots hsplit
  have ht := reflected_prod F.roots hz (fun r hr => hs r (isRoot_of_mem_roots hr))
  rw [hcard, eval_eq_prod_roots_sub_of_splits_id hsplit,
    eval_eq_prod_roots_sub_of_splits_id hsplit, norm_mul, norm_mul]
  simpa only [mul_left_comm, Polynomial.map_id] using mul_le_mul_of_nonneg_left ht (norm_nonneg F.leadingCoeff)

/-- The reflection inequality for a sequence of stable delayed closures, at an
arbitrary point outside the unit disk. -/
theorem exterior_dominance (D B : ℂ[X]) (hD : D ≠ 0) (hdeg : B.natDegree ≤ D.natDegree)
    (hs : ∃ᶠ ν : ℕ in atTop, SchurStable (X^ν * D - B)) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖z‖^D.natDegree * ‖B.eval (conj z)⁻¹‖ ≤ ‖D.eval z‖ := by
  let w := (conj z)⁻¹
  have hn : z ≠ 0 := by intro h; norm_num [h] at hz
  have hw : ‖w‖ < 1 := by simpa [w, norm_inv] using (inv_lt_one_of_one_lt₀ hz)
  have hi : ‖z⁻¹‖ < 1 := by simpa [norm_inv] using (inv_lt_one_of_one_lt₀ hz)
  have hl := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).mul_const (D.eval w)).sub_const (B.eval w)).norm
  have hr := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi).mul_const (B.eval z)).const_sub (D.eval z)
  have hev : ∃ᶠ ν : ℕ in atTop,
      ‖z‖^D.natDegree * ‖w^ν * D.eval w - B.eval w‖ ≤ ‖D.eval z - z⁻¹^ν * B.eval z‖ := by
    apply (hs.and_eventually (eventually_gt_atTop 0)).mono
    rintro ν ⟨hν, hpos⟩
    have hg : (X^ν * D - B).natDegree = ν + D.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow_mul ν hD]
      · omega
      · rw [natDegree_X_pow_mul ν hD]; omega
    have h := schur_reflection hν hz
    rw [hg, pow_add] at h
    simp only [eval_sub, eval_mul, eval_pow, eval_X] at h
    have hf : z^ν * D.eval z - B.eval z =
          z^ν * (D.eval z - z⁻¹^ν * B.eval z) := by
      rw [inv_pow]; field_simp
    rw [hf, norm_mul, norm_pow] at h
    apply (le_of_mul_le_mul_left _ (pow_pos (lt_trans zero_lt_one hz) ν))
    simpa only [mul_assoc, w] using h
  have lim := le_of_tendsto_of_frequently
    ((hl.const_mul (‖z‖^D.natDegree)).sub hr.norm)
    (hev.mono (fun _ h => sub_nonpos.mpr h))
  simpa [w, sub_nonpos] using lim

/-- Stability along any unbounded set of integer delays forces the weak
gain inequality at every point of the unit circle, including tangencies. -/
theorem boundary_dominance_of_frequently (D B : ℂ[X]) (hD : D ≠ 0) (hdeg : B.natDegree ≤ D.natDegree)
    (hs : ∃ᶠ ν : ℕ in atTop, SchurStable (X^ν * D - B)) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖B.eval z‖ ≤ ‖D.eval z‖ := by
  let f : ℝ → ℂ := fun t => (t : ℂ) * z
  have hf : Continuous f := Complex.continuous_ofReal.mul continuous_const
  have hu : (conj z)⁻¹ = z := by
    rw [Complex.inv_def]
    simp [Complex.normSq_eq_norm_sq, hz]
  have hw : conj (f 1) ≠ 0 := by
    change conj ((1 : ℝ) * z) ≠ 0
    simpa only [Complex.ofReal_one, one_mul, ne_eq, map_eq_zero] using
      (show z ≠ 0 by intro h; norm_num [h] at hz)
  have hleft : ContinuousAt (fun t => ‖f t‖^D.natDegree * ‖B.eval (conj (f t))⁻¹‖) 1 :=
    ((hf.norm.pow _).continuousAt).mul ((B.continuous.continuousAt.comp
      ((Complex.continuous_conj.comp hf).continuousAt.inv₀ hw)).norm)
  have hright : ContinuousAt (fun t => ‖D.eval (f t)‖) 1 := (D.continuous.comp hf).norm.continuousAt
  have hlim := le_of_tendsto_of_tendsto
    (hleft.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
    (hright.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
    ((show ∀ᶠ t : ℝ in 𝓝[Set.Ioi 1] 1, 1 < t from self_mem_nhdsWithin).mono (fun t (ht : 1 < t) =>
      exterior_dominance D B hD hdeg hs (z := f t) (by
        simpa [f, norm_mul, hz, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one ht)] using ht)))
  simpa [f, hz, hu] using hlim

/-- Tail form used by the exact stability criterion. -/
theorem boundary_dominance (D B : ℂ[X]) (hD : D ≠ 0) (hdeg : B.natDegree ≤ D.natDegree)
    (hs : ∀ᶠ ν : ℕ in atTop, SchurStable (X^ν * D - B)) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖B.eval z‖ ≤ ‖D.eval z‖ :=
  boundary_dominance_of_frequently D B hD hdeg hs.frequently z hz

/-- A strict gain excess rules out stability for every sufficiently long
delay in the selected phase. -/
theorem eventually_not_schur_of_strict_excess (D B : ℂ[X]) (hD : D ≠ 0)
    (hdeg : B.natDegree ≤ D.natDegree) {z : ℂ} (hz : ‖z‖ = 1)
    (hgt : ‖D.eval z‖ < ‖B.eval z‖) :
    ∀ᶠ ν : ℕ in atTop, ¬ SchurStable (X^ν * D - B) := by
  by_contra hf
  exact (not_le_of_gt hgt) (boundary_dominance_of_frequently D B hD hdeg hf z hz)

end Joint.GainConverse
end
end CombinedSource37

/-! Source module Joint.ZohTaylor -/
section CombinedSource38

namespace Joint.Zoh

open Set

/-- The Taylor enclosure used by the companion interval computation. -/
theorem exp_neg_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - ∑ k ∈ Finset.range (n+1), (-x)^k / (k.factorial:ℝ)| ≤
      x^(n+1)/((n+1).factorial:ℝ) := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    have H : ∑ k ∈ Finset.range (n+1), (0:ℝ)^k / (k.factorial:ℝ) = 1 := by
      rw [Finset.sum_eq_single 0] <;> simp_all
    simp [H]
  let f : ℝ → ℝ := fun t => Real.exp ((-1)*t)
  have smooth (k : ℕ) : ContDiff ℝ k f := by dsimp [f]; fun_prop
  have hd (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 x) :
      iteratedDerivWithin k f (Icc 0 x) t = (-1:ℝ)^k * Real.exp (-t) := by
    have he : iteratedDerivWithin k f (Icc 0 x) t = iteratedDeriv k f t := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hp) (smooth k).contDiffAt ht]
    rw [he]; unfold f; rw [iteratedDeriv_exp_const_mul]; simp
  obtain ⟨t,ht,hr⟩ := taylor_mean_remainder_lagrange (f := f) (n := n) hp (smooth n).contDiffOn
    (((smooth (n+1)).contDiffOn.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_Icc hp)).mono Ioo_subset_Icc_self)
  rw [taylor_within_apply, hd _ (Ioo_subset_Icc_self ht), sub_zero] at hr
  have hs : ∑ k ∈ Finset.range (n+1), (((k.factorial:ℝ)⁻¹*(x-0)^k) • iteratedDerivWithin k f (Icc 0 x) 0) =
      ∑ k ∈ Finset.range (n+1), (-x)^k/(k.factorial:ℝ) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hd k (by exact ⟨le_rfl, hp.le⟩), neg_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul, ← neg_one_mul x, mul_pow]
    ring
  simp only [sub_zero] at hs
  rw [hs] at hr
  simp only [f, neg_one_mul] at hr
  rw [hr, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hp.le, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))) (by positivity)

end Joint.Zoh
end CombinedSource38

/-! Source module Joint.CascadeHistorical -/
section CombinedSource39

/-! Historical 2007 predictor. A Taylor remainder encloses its exact sampled pole.
A quartic expansion around a rational witness encloses the gain threshold on
both sides, without evaluating any floating-point trigonometric function. -/
namespace Joint.CascadeHistorical

noncomputable section

abbrev pole : ℝ := Real.exp (-(10/3:ℝ))
private abbrev lo : ℝ := 3567399334725 / 100000000000000
private abbrev hi : ℝ := 3567399334726 / 100000000000000
abbrev lowerGain : ℝ := 145471332 / 100000000
abbrev upperGain : ℝ := 145471334 / 100000000
abbrev witness : ℝ := 650266 / 1000000

/-- A rational enclosure for the exact ZOH parameter. -/
theorem pole_interval : lo < pole ∧ pole < hi := by
  have h := Zoh.exp_neg_taylor 32 (show (0:ℝ) ≤ 10/3 by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> norm_num [lo, hi, pole] <;> linarith

def c (r : ℝ) : ℝ := 1 - 13*r/3
def b (r : ℝ) : ℝ := r*(r+7/3)
def cubicSq (x : ℝ) : ℝ := 100-176*x+60*x^2+80*x^3
def numeratorSq (r x : ℝ) : ℝ := (10+6*x)*(1+r^2-2*r*x)^2
def denominatorSq (r x : ℝ) : ℝ := cubicSq x * (c r ^ 2 + b r ^ 2 + 2*c r*b r*x)
def gap (k r x : ℝ) : ℝ := denominatorSq r x - k^2*numeratorSq r x

-- The coefficients below are those of gap(k,r,witness+y) in ascending order.
private abbrev d₀ := cubicSq witness
private abbrev d₁ : ℝ := -176+120*witness+240*witness^2
private abbrev d₂ : ℝ := 60+240*witness
private abbrev e (r : ℝ) := c r^2+b r^2+2*c r*b r*witness
private abbrev f (r : ℝ) := 2*c r*b r
private abbrev j (r : ℝ) := 1+r^2-2*r*witness
private abbrev m : ℝ := 10+6*witness
private def q₀ (k r : ℝ) := gap k r witness
private def q₁ (k r : ℝ) := d₀*f r+d₁*e r-k^2*(6*j r^2-4*m*j r*r)
private def q₂ (k r : ℝ) := d₁*f r+d₂*e r-k^2*(4*m*r^2-24*j r*r)
private def q₃ (k r : ℝ) := d₂*f r+80*e r-k^2*24*r^2
private def q₄ (r : ℝ) := 80*f r

private theorem expansion (k r y : ℝ) : gap k r (witness+y) =
    q₀ k r + q₁ k r*y + (q₂ k r + q₃ k r*y + q₄ r*y^2)*y^2 := by
  unfold q₀ q₁ q₂ q₃ q₄ gap numeratorSq denominatorSq d₀ d₁ d₂ e f j m cubicSq
  ring

set_option maxHeartbeats 1500000 in
private theorem coefficients {r : ℝ} (hl : lo ≤ r) (hu : r ≤ hi) :
    1/5000000 < q₀ lowerGain r ∧ -(1/1000) < q₁ lowerGain r ∧
    q₁ lowerGain r < 0 ∧ 178 < q₂ lowerGain r ∧
    95 < q₃ lowerGain r ∧ q₃ lowerGain r < 96 ∧ 0 < q₄ r ∧
    q₀ upperGain r < 0 := by
  have h0 : 0 ≤ lo := by norm_num [lo]
  have h2l := pow_le_pow_left₀ h0 hl 2
  have h2u := pow_le_pow_left₀ (h0.trans hl) hu 2
  have h3l := pow_le_pow_left₀ h0 hl 3
  have h3u := pow_le_pow_left₀ (h0.trans hl) hu 3
  have h4l := pow_le_pow_left₀ h0 hl 4
  have h4u := pow_le_pow_left₀ (h0.trans hl) hu 4
  norm_num [lo, hi] at hl hu h2l h2u h3l h3u h4l h4u
  unfold q₀ q₁ q₂ q₃ q₄ gap numeratorSq denominatorSq d₀ d₁ d₂ e f j m cubicSq c b
  norm_num [upperGain, lowerGain, witness]
  ring_nf
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem quartic_positive {v₀ v₁ v₂ v₃ v₄ y : ℝ}
    (h₀ : 1/5000000 < v₀) (h₁l : -(1/1000) < v₁) (h₁u : v₁ < 0)
    (h₂ : 178 < v₂) (h₃l : 95 < v₃) (h₃u : v₃ < 96) (h₄ : 0 < v₄)
    (hy : -(1651/1000:ℝ) ≤ y) :
    0 < v₀ + v₁*y + (v₂ + v₃*y + v₄*y^2)*y^2 := by
  have hqy : -159 ≤ v₃*y := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ v₃) (sub_nonneg.mpr hy)]
  have hA : 4 ≤ v₂ + v₃*y + v₄*y^2 := by linarith [mul_nonneg h₄.le (sq_nonneg y)]
  have hs : v₁^2 ≤ (1/1000:ℝ)^2 := sq_le_sq' h₁l.le (h₁u.le.trans (by norm_num))
  nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg y), h₀, hs, sq_nonneg (2*y+v₁/4)]

/-- Strict lower side of the universal margin for every frequency cosine. -/
theorem lower_gap {x : ℝ} (hx : -1 ≤ x) : 0 < gap lowerGain pole x := by
  obtain ⟨h₀,h₁l,h₁u,h₂,h₃l,h₃u,h₄,_⟩ :=
    coefficients pole_interval.1.le pole_interval.2.le
  have hy : -(1651/1000:ℝ) ≤ x-witness := by unfold witness; linarith
  convert quartic_positive h₀ h₁l h₁u h₂ h₃l h₃u h₄ hy using 1
  simpa only [add_sub_cancel] using expansion lowerGain pole (x - witness)

/-- The upper side fails at this one rational witness. -/
theorem witness_gap : gap upperGain pole witness < 0 :=
  (coefficients pole_interval.1.le pole_interval.2.le).2.2.2.2.2.2.2

/-- The unreduced factors whose quotient is the historical opened input response. -/
def numZ (r : ℝ) (z : ℂ) : ℂ := z*(3*z+1)*(z-r)^2
def denZ (r : ℝ) (z : ℂ) : ℂ := (10*z^3-5*z^2+2*z+1)*((c r:ℂ)*z+b r)
def response (z : ℂ) : ℂ := numZ pole z / denZ pole z

private theorem circle {z : ℂ} (hz : ‖z‖ = 1) : z.re^2+z.im^2-1=0 := by
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  linarith

private theorem factors {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖(3*z+1)‖^2 = 10+6*z.re ∧ ‖(z-r)‖^2 = 1+r^2-2*r*z.re ∧
    ‖(10*z^3-5*z^2+2*z+1)‖^2 = cubicSq z.re ∧
    ‖((c r:ℂ)*z+b r)‖^2 = c r^2+b r^2+2*c r*b r*z.re := by
  have h := circle hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Complex.sq_norm, Complex.normSq_apply] <;>
    norm_num [cubicSq, pow_succ, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im]
  · linear_combination 9*h
  · linear_combination h
  · linear_combination (100*z.re^4-100*z.re^3+200*z.re^2*z.im^2+165*z.re^2-
      100*z.re*z.im^2-180*z.re+100*z.im^4+85*z.im^2+99)*h
  · linear_combination (c r)^2*h

/-- Signed gap between the squared complex denominator and numerator on the unit circle. -/
theorem transfer_gap (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    gap k pole z.re = ‖denZ pole z‖^2-k^2*‖numZ pole z‖^2 := by
  obtain ⟨hs, hp, hd, hc⟩ := factors hz pole
  unfold gap numeratorSq denominatorSq numZ denZ
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hz, one_mul, mul_pow, mul_pow,
    pow_right_comm ‖z-(pole:ℂ)‖ 2 2, hs, hp, hd, hc]

private theorem lower_at {z : ℂ} (hz : ‖z‖ = 1) :
    lowerGain*‖numZ pole z‖ < ‖denZ pole z‖ := by
  have hg := lower_gap (x := z.re) ((abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).1)
  rw [transfer_gap lowerGain hz] at hg
  exact lt_of_not_ge (fun h => by
    have h' := sq_le_sq' (show -(lowerGain*‖numZ pole z‖) ≤ ‖denZ pole z‖ by
      have hk : 0 ≤ lowerGain := by norm_num [lowerGain]
      linarith [mul_nonneg hk (norm_nonneg (numZ pole z)),norm_nonneg (denZ pole z)]) h
    nlinarith only [h',hg])

private theorem den_pos {z : ℂ} (hz : ‖z‖ = 1) : 0 < ‖denZ pole z‖ :=
  lt_of_le_of_lt (mul_nonneg (by norm_num [lowerGain]) (norm_nonneg _)) (lower_at hz)

/-- For every frequency the original input response is strictly below 1/1.45471332. -/
theorem response_lower_margin {z : ℂ} (hz : ‖z‖ = 1) : lowerGain*‖response z‖ < 1 := by
  rw [response,norm_div,← mul_div_assoc,div_lt_one (den_pos hz)]
  exact lower_at hz

/-- A rational strict gain bound for the historical physical loop. -/
theorem response_lt_seven_tenths {z : ℂ} (hz : ‖z‖ = 1) : ‖response z‖ < 7/10 := by
  have h := response_lower_margin hz
  unfold lowerGain at h
  linarith

/-- Explicit point on the unit circle at which the upper test gain fails. -/
theorem exists_upper_excess : ∃ z : ℂ, ‖z‖=1 ∧ 1 < upperGain*‖response z‖ := by
  let z : ℂ := ⟨witness,Real.sqrt (1-witness^2)⟩
  have hs : 0 ≤ 1-witness^2 := by norm_num [witness]
  have hz : ‖z‖ = 1 := by
    have h : ‖z‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply]; change witness*witness + _*_ = 1; nlinarith [Real.sq_sqrt hs]
    nlinarith [norm_nonneg z]
  refine ⟨z,hz,?_⟩
  have hg : gap upperGain pole z.re < 0 := witness_gap
  rw [transfer_gap upperGain hz] at hg
  rw [response,norm_div,← mul_div_assoc,one_lt_div (den_pos hz)]
  have hk : 0 ≤ upperGain := by norm_num [upperGain]
  by_contra! h
  have h' := sq_le_sq' (show -‖denZ pole z‖ ≤ upperGain*‖numZ pole z‖ by
    linarith [mul_nonneg hk (norm_nonneg (numZ pole z)),norm_nonneg (denZ pole z)]) h
  nlinarith only [h',hg]

private abbrev circleSet := Metric.sphere (0:ℂ) 1
private theorem mem_circle {z : ℂ} : z ∈ circleSet ↔ ‖z‖=1 := by
  simp [circleSet, Metric.mem_sphere]

private theorem max_circle (f : ℂ → ℝ) (hf : ContinuousOn f circleSet) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ w : ℂ, ‖w‖=1 → f w ≤ f z := by
  have hne : circleSet.Nonempty := ⟨1, mem_circle.mpr (by simp)⟩
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn hne hf
  exact ⟨z,mem_circle.mp hz,fun _ hw => hm (mem_circle.mpr hw)⟩

private theorem response_cont : ContinuousOn response circleSet := by
  unfold response
  apply ContinuousOn.div
  · unfold numZ; fun_prop
  · unfold denZ; fun_prop
  · intro z hz
    exact norm_pos_iff.mp (den_pos (mem_circle.mp hz))

private theorem max_exists : ∃ z : ℂ, ‖z‖=1 ∧ ∀ w : ℂ, ‖w‖=1 → ‖response w‖ ≤ ‖response z‖ :=
  max_circle _ response_cont.norm

/-- The maximum is attained since the rational denominator is nonzero on the circle. -/
def peakPoint : ℂ := Classical.choose max_exists

def peak : ℝ := ‖response peakPoint‖
def gainMargin : ℝ := 1/peak

theorem peak_spec : ‖peakPoint‖ = 1 ∧ ∀ w : ℂ, ‖w‖=1 → ‖response w‖ ≤ peak :=
  Classical.choose_spec max_exists

private theorem half_lt_peak : 1/2 < peak := by
  obtain ⟨z,hz,he⟩ := exists_upper_excess
  have h := peak_spec.2 z hz
  unfold upperGain at he
  linarith

private theorem peak_pos : 0 < peak := lt_trans (by norm_num) half_lt_peak

/-- Strict two-sided enclosure of the inverse of the actual maximum. -/
theorem margin_enclosure : lowerGain < gainMargin ∧ gainMargin < upperGain := by
  obtain ⟨z,hz,he⟩ := exists_upper_excess
  constructor
  · exact (lt_div_iff₀ peak_pos).mpr (response_lower_margin peak_spec.1)
  · apply (div_lt_iff₀ peak_pos).mpr
    exact he.trans_le (mul_le_mul_of_nonneg_left (peak_spec.2 z hz) (by norm_num [upperGain]))

/-- The DC value of the original model and regulator, before gain calibration. -/
theorem response_one : response 1 = 1/2 := by
  have hn := norm_pos_iff.mp (den_pos (z:=1) (by simp))
  rw [response,div_eq_iff hn]
  unfold denZ numZ c b
  push_cast
  ring

/-- At the sharp gain margin, strict attenuation away from DC and the DC
normalization imply a uniform strict small-gain bound for this plant phase. -/
theorem return_below_margin {K : ℝ} (hK : 0 < K) (hlim : K ≤ gainMargin) {P : ℂ → ℂ} (hP : ContinuousOn P (Metric.sphere (0:ℂ) 1))
    (hDC : P 1 = (K:ℂ))
    (hstrict : ∀ z : ℂ, ‖z‖=1 → z ≠ 1 → ‖P z‖ < K) :
    ∃ q : ℝ, q < 1 ∧ ∀ z : ℂ, ‖z‖=1 → ‖P z * response z‖ ≤ q := by
  obtain ⟨z,hz,hm⟩ := max_circle (fun z => ‖P z*response z‖) ((hP.mul response_cont).norm)
  refine ⟨_, ?_, hm⟩
  have he : gainMargin * peak = 1 := div_mul_cancel₀ _ (ne_of_gt peak_pos)
  by_cases hd : z=1
  · subst z
    rw [hDC,response_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hK]
    norm_num
    have hb := margin_enclosure.2
    unfold upperGain at hb
    linarith
  · rw [norm_mul,← he]
    calc
      ‖P z‖*‖response z‖ ≤ ‖P z‖*peak := mul_le_mul_of_nonneg_left (peak_spec.2 z hz) (norm_nonneg _)
      _ < gainMargin*peak := mul_lt_mul_of_pos_right ((hstrict z hz hd).trans_le hlim) peak_pos

/-- Strictness of a single phase at the endpoint without assuming a common gap across plants. -/
theorem endpoint_return {P : ℂ → ℂ} (hP : ContinuousOn P (Metric.sphere (0:ℂ) 1))
    (hDC : P 1 = (gainMargin:ℂ))
    (hstrict : ∀ z : ℂ, ‖z‖=1 → z ≠ 1 → ‖P z‖ < gainMargin) :
    ∃ q : ℝ, q < 1 ∧ ∀ z : ℂ, ‖z‖=1 → ‖P z * response z‖ ≤ q :=
  return_below_margin (one_div_pos.mpr peak_pos) le_rfl hP hDC hstrict

/-- Above the threshold, sufficiently fast first-order sampled poles break
small gain already at a single frequency, the maximizer of the historical map. -/
theorem fast_phase_excess {K : ℝ} (hK : gainMargin < K) :
    ∀ᶠ p : ℝ in nhds 0,
      1 < ‖((K:ℂ)*(1-p)/(peakPoint-p))*response peakPoint‖ := by
  have hz : peakPoint ≠ 0 := by intro h; simpa [h] using peak_spec.1
  have hk : 0 < K := (one_div_pos.mpr peak_pos).trans hK
  have he := (div_lt_iff₀ peak_pos).mp hK
  have hcont : ContinuousAt (fun p : ℝ => ‖((K:ℂ)*(1-p)/(peakPoint-p))*response peakPoint‖) 0 := by
    apply ContinuousAt.norm
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hz
  apply Filter.Tendsto.eventually_const_lt _ hcont
  simpa only [Complex.ofReal_zero,sub_zero,mul_one,norm_mul,norm_div,peak_spec.1,div_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,peak] using he

open scoped ComplexConjugate

/-- The closed endpoint is valid for the actual cascade at every measurement phase,
using its continuous-time exponential kernels and the forward-shift frequency z. -/
theorem cascade_below_margin {T H θ K : ℝ} (hK : 0 < K) (hlim : K ≤ gainMargin) (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) :
    let B := CascadeHeld.coeff (fun s => K * CascadeHeld.cascadeImpulse T tail s) H θ
    ∃ q : ℝ, q < 1 ∧ ∀ z : ℂ, ‖z‖=1 → ‖(∑' n : ℕ, (B n:ℂ)*(conj z)^n)*response z‖ ≤ q := by
  let g := fun s => K * CascadeHeld.cascadeImpulse T tail s
  let B := CascadeHeld.coeff g H θ
  obtain ⟨hi,_,hp,_⟩ := CascadeHeld.cascade_density hT tail hTail
  have hb : Summable B := (CascadeHeld.coeff_hasSum hH hθ g
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi).const_mul K)).summable
  have hn : ∀ i, 0 ≤ B i := CascadeHeld.coeff_nonneg hH hθ g (fun s hs => mul_nonneg hK.le (hp s hs))
  apply return_below_margin hK hlim (P := fun z => ∑' n : ℕ, (B n:ℂ)*(conj z)^n)
  · apply continuousOn_tsum (fun n => continuousOn_const.mul (Complex.continuous_conj.pow n).continuousOn) hb
    intro n z hz
    simp only [norm_mul, norm_pow, Complex.norm_conj, mem_circle.mp hz, one_pow, mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n),le_refl]
  · simpa only [map_one] using (CascadeHeld.cascade_gain hT hH hθ hK tail hTail).2
  · intro z hz hne
    apply CascadeHeld.cascade_gain_off_dc hT hH hθ hK tail hTail
    · simpa only [Complex.norm_conj] using hz
    · intro he
      exact hne (by simpa using congrArg (fun z : ℂ => conj z) he)

/-- In particular, the universal margin is attained for every physical cascade. -/
theorem cascade_endpoint {T H θ : ℝ} (hT : 0 < T) (hH : 0 < H) (hθ : 0 ≤ θ)
    (tail : List ℝ) (hTail : ∀ S ∈ tail, 0 < S) :
    let B := CascadeHeld.coeff (fun s => gainMargin * CascadeHeld.cascadeImpulse T tail s) H θ
    ∃ q : ℝ, q < 1 ∧ ∀ z : ℂ, ‖z‖=1 → ‖(∑' n : ℕ, (B n:ℂ)*(conj z)^n)*response z‖ ≤ q :=
  cascade_below_margin (one_div_pos.mpr peak_pos) le_rfl hT hH hθ tail hTail

/-- Every factor of the denominator is nonzero outside the unit circle as well.
The physical controller poles of the historical scalar reduction are Schur. -/
theorem den_exterior {z : ℂ} (hz : 1 ≤ ‖z‖) : denZ pole z ≠ 0 := by
  obtain ⟨hrl,hru⟩ := pole_interval
  have hr : 0 < pole := Real.exp_pos _
  have h1 : pole < 1/25 := lt_trans hru (by norm_num [hi])
  have h2 := pow_le_pow_left₀ hr.le h1.le 2
  have hb : 0 < b pole := mul_pos hr (by linarith)
  have hcb : b pole < c pole := by unfold c b; nlinarith only [h1,h2]
  have hc : 0 < c pole := hb.trans hcb
  apply mul_ne_zero
  · intro h
    have he : (10:ℂ)*z^3 = 5*z^2-2*z-1 := by linear_combination h
    have he' := calc
      ‖(10:ℂ)*z^3‖ = ‖5*z^2-2*z-1‖ := congrArg norm he
      _ ≤ ‖5*z^2-2*z‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖(5:ℂ)*z^2‖+‖(2:ℂ)*z‖+‖(1:ℂ)‖ := add_le_add_right (norm_sub_le _ _) _
    norm_num [norm_mul,norm_pow] at he'
    have hp : ‖z‖ ≤ ‖z‖^2 := by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
    have ht : ‖z‖^2 ≤ ‖z‖^3 := by nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hz)]
    linarith
  · intro h
    have he : (c pole:ℂ)*z = -(b pole:ℂ) := eq_neg_of_add_eq_zero_left h
    have hx := congrArg norm he
    rw [norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hc,abs_of_pos hb] at hx
    linarith [mul_le_mul_of_nonneg_left hz hc.le]

/-- The original transfer written directly at the two slow block ports. -/
def slowModel (z : ℂ) : ℂ := z*((c pole:ℂ)*z+b pole)/(z-pole)^2
def inner (z : ℂ) : ℂ := (3*z+1)/(7*z-3)

/-- The scalar reduction follows from the historical summing equation on the
whole exterior of the disk, with all the inverses in this derivation defined. -/
theorem block_response {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (inner z / slowModel z) / (1 + (1-z⁻¹+(z⁻¹)^2)*inner z) = response z := by
  have hD := den_exterior hz
  have hd : (10*z^3-5*z^2+2*z+1) ≠ 0 := left_ne_zero_of_mul hD
  have hc : ((c pole:ℂ)*z+b pole) ≠ 0 := right_ne_zero_of_mul hD
  have hz0 : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; linarith
  have h7 : 7*z-3 ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    norm_num [norm_mul] at he
    linarith
  have hr : z-(pole:ℂ) ≠ 0 := by
    intro h
    have he : z=(pole:ℂ) := sub_eq_zero.mp h
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hz
    have hu := pole_interval.2
    unfold hi at hu
    linarith
  have hfb : 1+(1-z⁻¹+(z⁻¹)^2)*inner z = (10*z^3-5*z^2+2*z+1)/((7*z-3)*z^2) := by
    unfold inner
    generalize ha : 7*z-3 = A at h7 ⊢
    field_simp [hz0,h7] <;> rw [← ha] <;> ring
  rw [hfb]
  unfold inner slowModel response numZ denZ
  generalize ha : 7*z-3 = A at h7 ⊢
  generalize hb : (c pole:ℂ)*z+b pole = B at hc ⊢
  generalize hr' : z-(pole:ℂ) = R at hr ⊢
  generalize hd' : 10*z^3-5*z^2+2*z+1 = D at hd ⊢
  field_simp [hz0, h7, hr, hc, hd] <;> ring

open Polynomial Filter
open scoped Topology

/-- Cleared numerator and denominator for the phase-zero sample of a first-order
hold plant in series with the historical model and regulator. -/
def fastDen (p : ℝ) : ℂ[X] := (X-C (p:ℂ)) *
  ((C 10*X^3-C 5*X^2+C 2*X+1)*(C (c pole:ℂ)*X+C (b pole:ℂ)))
def fastNum (K p : ℝ) : ℂ[X] := C ((K:ℂ)*(1-p)) *
  (X*(C 3*X+1)*(X-C (pole:ℂ))^2)

private theorem fast_degree (K p : ℝ) : (fastNum K p).natDegree ≤ (fastDen p).natDegree := by
  have hc : c pole ≠ 0 := by
    have hb := pole_interval.2
    unfold hi at hb
    unfold c
    linarith
  have hd : (fastDen p).natDegree = 5 := by
    unfold fastDen
    compute_degree!
  rw [hd]; unfold fastNum; compute_degree!

private theorem fast_eval (K p : ℝ) (z : ℂ) :
    (fastNum K p).eval z / (fastDen p).eval z = ((K:ℂ)*(1-p)/(z-p))*response z := by
  simp only [fastDen,fastNum, response,numZ,denZ,eval_add,eval_sub,eval_mul,eval_pow,
    eval_C,eval_X,eval_one,div_mul_div_comm]

open MeasureTheory Set

/-- The impulse mass in a full bin, computed from the actual first-order
continuous kernel. The formula works at an arbitrary sampling period. -/
theorem first_order_tap {T H : ℝ} (_hT : 0 < T) (hH : 0 < H) (K : ℝ) (n : ℕ) :
    CascadeHeld.coeff (fun s => K * CascadeHeld.lagImpulse T s) H 0 (n+1) =
      K*(1-Real.exp (-H/T))*(Real.exp (-H/T))^n := by
  let a := (n:ℝ)*H
  let v := ((n:ℝ)+1)*H
  have hav : a ≤ v := by dsimp [a,v]; linarith
  change (∫ s in Ico _ _, K * CascadeHeld.lagImpulse T s) = _
  simp only [CascadeHeld.edge,Nat.cast_succ,add_zero]
  rw [integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hav]
  let F : ℝ → ℝ := fun s => -K * Real.exp ((-T⁻¹)*s)
  have hd (s : ℝ) : HasDerivAt F (K * CascadeHeld.lagImpulse T s) s := by
    have h := ((((hasDerivAt_id s).const_mul (-T⁻¹)).exp).const_mul (-K))
    simp only [id_eq] at h
    convert h using 1
    unfold CascadeHeld.lagImpulse
    ring
  have hi : IntervalIntegrable (fun s => K * CascadeHeld.lagImpulse T s) volume a v := by
    apply Continuous.intervalIntegrable; unfold CascadeHeld.lagImpulse; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  have e₁ : (-T⁻¹)*a = n*(-H/T) := by dsimp [a]; ring
  have e₂ : (-T⁻¹)*v = n*(-H/T)+(-H/T) := by dsimp [v]; ring
  change F v-F a = _
  simp only [F,e₁,e₂,Real.exp_add,Real.exp_nat_mul]
  ring

/-- Fourier series of those held bins on the unit circle, written in the
forward-shift variable z. The zero bin vanishes at phase zero. -/
theorem first_order_transfer {T H : ℝ} (hT : 0 < T) (hH : 0 < H) (K : ℝ)
    {z : ℂ} (hz : ‖z‖=1) :
    (∑' n : ℕ, (CascadeHeld.coeff (fun s => K * CascadeHeld.lagImpulse T s) H 0 n:ℂ)*(z⁻¹)^n) =
    (K:ℂ)*(1-(Real.exp (-H/T):ℂ))/(z-(Real.exp (-H/T):ℂ)) := by
  let p := Real.exp (-H/T)
  let f (n : ℕ) := (CascadeHeld.coeff (fun s => K * CascadeHeld.lagImpulse T s) H 0 n:ℂ)*(z⁻¹)^n
  have hp : 0 < p := Real.exp_pos _
  have hp' : p < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hH) hT)
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hv : ‖(p:ℂ)*z⁻¹‖ < 1 := by
    simpa only [norm_mul,norm_inv,hz,inv_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using hp'
  have hs : HasSum (fun n : ℕ => f (n+1)) ((K:ℂ)*(1-p)*z⁻¹*(1-(p:ℂ)*z⁻¹)⁻¹) := by
    convert (hasSum_geometric_of_norm_lt_one hv).mul_left ((K:ℂ)*(1-p)*z⁻¹) using 1
    funext n
    dsimp only [f]
    rw [first_order_tap hT hH]
    change ((K*(1-p)*p^n:ℝ):ℂ) * z⁻¹^(n+1) = _
    push_cast
    rw [mul_pow,pow_succ]
    ring
  have hzv : (1:ℂ)-(p:ℂ)*z⁻¹ ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hv
    exact (lt_irrefl _ hv)
  have hpz : z-(p:ℂ) ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hz
    linarith
  have hsum : Summable f := (summable_nat_add_iff 1).mp hs.summable
  change (∑' n, f n) = _
  rw [← hsum.sum_add_tsum_nat_add 1,Finset.sum_range_one,hs.tsum_eq]
  have h0 : f 0 = 0 := by simp [f,CascadeHeld.coeff,CascadeHeld.bin,CascadeHeld.edge]
  rw [h0,zero_add]
  change _ = (K:ℂ)*(1-p)/(z-p)
  field_simp [hz0,hzv,hpz]

/-- The unreduced first-order counterexample polynomials realize the physical
sample-and-hold plant and the historical feedback blocks on the unit circle. -/
theorem fast_physical_return {T H : ℝ} (hT : 0 < T) (hH : 0 < H) (K : ℝ)
    {z : ℂ} (hz : ‖z‖=1) :
    (fastNum K (Real.exp (-H/T))).eval z / (fastDen (Real.exp (-H/T))).eval z =
      (∑' n : ℕ, (CascadeHeld.coeff (fun s => K * CascadeHeld.lagImpulse T s) H 0 n:ℂ)*(z⁻¹)^n)*
      ((inner z / slowModel z) / (1 + (1-z⁻¹+(z⁻¹)^2)*inner z)) := by
  rw [fast_eval, first_order_transfer hT hH K hz, block_response (le_of_eq hz.symm)]

/-- Exact sharpness at the physical frame period H=5. For all sufficiently
small positive lag constants T, all sufficiently long integer measurement
delays fail the Schur test for this concrete first-order physical plant. -/
theorem fast_time_constant_instability {K : ℝ} (hK : gainMargin < K) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ᶠ d : ℕ in atTop,
      ¬ Article15.SchurStable (X^d * fastDen (Real.exp (-5/T)) - fastNum K (Real.exp (-5/T))) := by
  have ht : Tendsto (fun T : ℝ => Real.exp (-5/T)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def] using Real.tendsto_exp_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (show (-5:ℝ)<0 by norm_num))
  filter_upwards [ht.eventually (fast_phase_excess hK)] with T hT
  let p := Real.exp (-5/T)
  change 1 < ‖((K:ℂ)*(1-p)/(peakPoint-p))*response peakPoint‖ at hT
  rw [← fast_eval, norm_div] at hT
  have hD : 0 < ‖(fastDen p).eval peakPoint‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg _)
    rw [he,div_zero] at hT
    linarith
  have hne : fastDen p ≠ 0 := by
    intro h
    simp [h] at hD
  exact GainConverse.eventually_not_schur_of_strict_excess _ _ hne (fast_degree K p) peak_spec.1 ((one_lt_div hD).mp hT)

end
end Joint.CascadeHistorical
end CombinedSource39

/-! Source module Joint.CascadeDecay -/
section CombinedSource40

/-! Explicit impulse moment bounds from an exponential decay estimate on the positive half-line. -/
noncomputable section
namespace Joint.CascadeDecay
open Set MeasureTheory

/-- Monomial times a decaying exponential, as used in the moment integrals. -/
def kernel (η : ℝ) (n : ℕ) (s : ℝ) : ℝ := s^n * Real.exp (-(η*s))

/-- Exact mass of an exponential monomial on the positive half-line. -/
theorem kernel_mass {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∫ s in Ici 0, kernel η n s = (n.factorial : ℝ) / η^(n+1) := by
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hη
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp_rw [Real.rpow_natCast] at h
  rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, Nat.cast_one, one_div, inv_pow] at h
  rw [integral_Ici_eq_integral_Ioi]
  simpa only [kernel, div_eq_inv_mul] using h

/-- Every nonnegative-integer moment of the decaying exponential is integrable. -/
theorem kernel_integrable {η : ℝ} (hη : 0 < η) (n : ℕ) :
    IntegrableOn (kernel η n) (Ici 0) := by
  by_contra hn
  have he := kernel_mass hη n
  rw [integral_undef hn] at he
  have : (0 : ℝ) < (n.factorial : ℝ) / η^(n+1) := by positivity
  linarith

/-- All input integrals in the synthesis rule are finite. The upper bounds are
the exact zeroth and quadratic-weighted moments of the exponential envelope. -/
theorem exponential_moment_bounds {g : ℝ → ℝ} {H η V : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hg : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hbound : ∀ s : ℝ, 0 ≤ s → |g s| ≤ V * Real.exp (-(η*s))) :
    IntegrableOn g (Ici 0) ∧ IntegrableOn (fun s => (1+s/H)^2 * |g s|) (Ici 0) ∧
    (∫ s in Ici 0, |g s|) ≤ V/η ∧
    (∫ s in Ici 0, (1+s/H)^2 * |g s|) ≤ (V/η)*(1+2/(η*H)+2/(η*H)^2) := by
  let μ := volume.restrict (Ici (0:ℝ))
  have h0 := kernel_integrable hη 0
  have h1 := kernel_integrable hη 1
  have h2 := kernel_integrable hη 2
  have hw : (fun s : ℝ => (1+s/H)^2 * (V*Real.exp (-(η*s)))) =
      (fun s => V*kernel η 0 s + (2*V/H)*kernel η 1 s + (V/H^2)*kernel η 2 s) := by
    funext s
    simp only [kernel, pow_zero, one_mul, pow_one]
    ring
  have he0 : IntegrableOn (fun s : ℝ => V*Real.exp (-(η*s))) (Ici 0) := by
    simpa [kernel] using h0.const_mul V
  have hew : IntegrableOn (fun s : ℝ => (1+s/H)^2 * (V*Real.exp (-(η*s)))) (Ici 0) := by
    rw [hw]
    exact ((h0.const_mul V).add (h1.const_mul (2*V/H))).add (h2.const_mul (V/H^2))
  have he : ∀ᵐ s ∂μ, |g s| ≤ V*Real.exp (-(η*s)) :=
    (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hbound)
  have he' : ∀ᵐ s ∂μ, (1+s/H)^2*|g s| ≤ (1+s/H)^2*(V*Real.exp (-(η*s))) :=
    he.mono (fun s hs => mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hgi : IntegrableOn g (Ici 0) := he0.mono' hg (by exact he)
  have hwi : IntegrableOn (fun s => (1+s/H)^2*|g s|) (Ici 0) := by
    apply hew.mono' ((by fun_prop : Continuous (fun s : ℝ => (1+s/H)^2)).aestronglyMeasurable.mul
      hg.norm)
    filter_upwards [he'] with s hs
    change abs ((1+s/H)^2 * abs (g s)) ≤ _
    rwa [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  refine ⟨hgi,hwi,?_,?_⟩
  · calc
      _ ≤ ∫ s in Ici 0, V*Real.exp (-(η*s)) := integral_mono_ae hgi.norm he0 he
      _ = V/η := by
        rw [integral_const_mul]
        have h := kernel_mass hη 0
        simp [kernel] at h
        rw [h]; ring
  · calc
      _ ≤ ∫ s in Ici 0, (1+s/H)^2 * (V*Real.exp (-(η*s))) := integral_mono_ae hwi hew he'
      _ = _ := by
        rw [show (∫ s in Ici 0, (1+s/H)^2 * (V*Real.exp (-(η*s)))) =
          ∫ s in Ici 0, V*kernel η 0 s + (2*V/H)*kernel η 1 s + (V/H^2)*kernel η 2 s
          from congrArg (fun f : ℝ → ℝ => ∫ s in Ici 0, f s) hw]
        have h01 : IntegrableOn (fun s => V*kernel η 0 s + (2*V/H)*kernel η 1 s) (Ici 0) :=
          (h0.const_mul V).add (h1.const_mul (2*V/H))
        rw [integral_add h01 (h2.const_mul (V/H^2)),
          integral_add (h0.const_mul V) (h1.const_mul (2*V/H))]
        simp only [integral_const_mul,kernel_mass hη]
        norm_num
        field_simp

open Polynomial Complex Filter Matrix
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem finite_step (s : Finset ℂ) (hs : ∀ z ∈ s, z.re < 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ z ∈ s, ∀ δ : ℝ, 0 < δ → δ ≤ e → ‖1+(δ:ℂ)*z‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e,he,h⟩ := ih (fun z hz => hs z (by simp [hz]))
    have ha := hs a (by simp)
    have hna : 0 < Complex.normSq a := Complex.normSq_pos.mpr (fun z => by simp [z] at ha)
    refine ⟨min e (-a.re / Complex.normSq a), lt_min he (div_pos (by linarith) hna), ?_⟩
    intro z hz δ hδ hδe
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hδa := (le_div_iff₀ hna).mp (hδe.trans (min_le_right _ _))
      have hsq : Complex.normSq (1+(δ:ℂ)*z) =
          1 + δ*(2*z.re + δ*Complex.normSq z) := by
        simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
      rw [← Complex.sq_norm] at hsq
      have hh : 2*z.re + δ*Complex.normSq z < 0 := by linarith
      nlinarith [mul_neg_of_pos_of_neg hδ hh, norm_nonneg (1+(δ:ℂ)*z)]
    · exact h z hz δ hδ (hδe.trans (min_le_left _ _))

/-- A sufficiently small forward Euler step of a Hurwitz matrix is Schur. -/
theorem exists_schur_euler_step (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, A.charpoly.eval z = 0 → z.re < 0) :
    ∃ δ : ℝ, 0 < δ ∧ Article15.SchurStable (1+(δ:ℂ) • A).charpoly := by
  classical
  obtain ⟨δ,hδ,hh⟩ := finite_step A.charpoly.roots.toFinset
    (fun z hz => hA z (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)))
  refine ⟨δ,hδ,?_⟩
  intro z hz
  let r : ℂ := (z-1)/(δ:ℂ)
  have hδn : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  let u := Units.mk0 (δ:ℂ) hδn
  have he : (δ:ℂ)*r+1=z := by dsimp [r]; field_simp [hδn] <;> ring
  have hz' := (Article15.mem_spectrum_iff_charpoly_eval _ _).mpr hz
  have ht : (δ:ℂ)*r ∈ spectrum ℂ ((δ:ℂ) • A) := by
    apply (spectrum.add_mem_add_iff (s := (1:ℂ))).mp
    simpa [he] using hz'
  have hr : r ∈ spectrum ℂ A := (spectrum.smul_mem_smul_iff (r := u)).mp ht
  have hroot := (Article15.mem_spectrum_iff_charpoly_eval _ _).mp hr
  have hzmem := (mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hroot
  rw [← he,add_comm]
  exact hh r (Multiset.mem_toFinset.mpr hzmem) δ hδ le_rfl

private theorem exp_bound_of_power_bound {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] {B : E} {C q : ℝ} 
    (hb : ∀ n : ℕ, ‖B^n‖ ≤ C*q^n) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ℂ ((t:ℂ) • B)‖ ≤ C * Real.exp (t*q) := by
  let v : ℕ → E := fun n => ((n.factorial:ℂ)⁻¹) • ((t:ℂ) • B)^n
  have hsv : Summable (fun n => ‖v n‖) := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) _
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℝ (t*q)).mul_left C
  have ht' : Real.exp (t*q) = NormedSpace.exp ℝ (t*q) := congrFun Real.exp_eq_exp_ℝ _
  rw [ht',← hs.tsum_eq,NormedSpace.exp_eq_tsum]
  refine (norm_tsum_le_tsum_norm hsv).trans (hsv.tsum_le_tsum (fun n => ?_) hs.summable)
  simp only [v,smul_pow,norm_smul,norm_inv,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs, norm_pow, abs_of_nonneg ht]
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (t^n*(C*q^n)) := by gcongr; exact hb n
    _ = _ := by rw [mul_pow]; ring

/-- The continuous semigroup of any Hurwitz matrix decays exponentially.
The proof Poisson-averages the powers of a sufficiently small Schur Euler step. -/
theorem hurwitz_semigroup_bound (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, A.charpoly.eval z = 0 → z.re < 0) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ t : ℝ, 0 ≤ t →
      Article15.matrixRowNorm (NormedSpace.exp ℂ ((t:ℂ) • A)) ≤ C*Real.exp (-(η*t)) := by
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨δ,hδ,he⟩ := exists_schur_euler_step A hA
  let B : Matrix ι ι ℂ := 1 + (δ:ℂ) • A
  obtain ⟨C,q,hC,hq,hql,hpow⟩ := Article15.matrix_exponential_of_charpoly_schur B he
  refine ⟨C,(1-q)/δ,hC,div_pos (by linarith) hδ,?_⟩
  intro t ht
  let v : ℝ := t/δ
  have hd : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hv : 0 ≤ v := div_nonneg ht hδ.le
  let f := algebraMap ℂ (Matrix ι ι ℂ)
  have heq : (t:ℂ) • A = f (-(v:ℂ)) + (v:ℂ) • B := by
    dsimp only [f,B]
    rw [Algebra.algebraMap_eq_smul_one,smul_add,smul_smul,neg_smul]
    rw [show (v:ℂ)*(δ:ℂ)=(t:ℂ) by exact_mod_cast (div_mul_cancel₀ t hδ.ne')]
    abel
  have hcomm : Commute (f (-(v:ℂ))) ((v:ℂ) • B) := Algebra.commutes _ _
  have hsplit : NormedSpace.exp ℂ ((t:ℂ) • A) =
      (Complex.exp (-(v:ℂ))) • NormedSpace.exp ℂ ((v:ℂ) • B) := by
    rw [heq,Matrix.exp_add_of_commute ℂ _ _ hcomm, ← NormedSpace.map_exp ℂ f
      (continuous_algebraMap ℂ _) (-(v:ℂ)), ← Complex.exp_eq_exp_ℂ]
    exact (Algebra.smul_def _ _).symm
  have hh (n : ℕ) : ‖B^n‖ ≤ C*q^n := by
    simpa only [Article15.matrixRowNorm,Matrix.linfty_opNorm_def] using hpow n
  have hex := exp_bound_of_power_bound hh hv
  rw [Article15.matrixRowNorm, ←Matrix.linfty_opNorm_def]
  rw [hsplit,norm_smul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  calc
    _ ≤ Real.exp (-v) * (C * Real.exp (v*q)) := mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le
    _ = C * Real.exp (-v + v*q) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; dsimp [v]; ring

/-- An impulse read at a physical row of the realization obeys an exponential
envelope for arbitrary input, output and hidden stable modes. -/
theorem hurwitz_impulse_bound (A : Matrix ι ι ℂ) (B Cₒ : ι → ℂ)
    (hA : ∀ z : ℂ, A.charpoly.eval z = 0 → z.re < 0) :
    ∃ V η : ℝ, 0 ≤ V ∧ 0 < η ∧ ∀ t : ℝ, 0 ≤ t →
      |(∑ i, Cₒ i * ((NormedSpace.exp ℂ ((t:ℂ) • A)) *ᵥ B) i).re| ≤ V*Real.exp (-(η*t)) := by
  obtain ⟨C,η,hC,hη,hb⟩ := hurwitz_semigroup_bound A hA
  refine ⟨(∑ i, ‖Cₒ i‖)*C*‖B‖,η,by positivity,hη,?_⟩
  intro t ht
  let M := NormedSpace.exp ℂ ((t:ℂ) • A)
  calc
    _ ≤ ‖∑ i, Cₒ i * (M *ᵥ B) i‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖Cₒ i * (M *ᵥ B) i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖Cₒ i‖ * (C*Real.exp (-(η*t))*‖B‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((Article15.mulVec_component_le_rowNorm M B i).trans
        (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Exact sampling at any positive period preserves the Schur stability of a Hurwitz plant. -/
theorem hurwitz_sampled_schur (A : Matrix ι ι ℂ) {H : ℝ} (hH : 0 < H)
    (hA : ∀ z : ℂ, A.charpoly.eval z = 0 → z.re < 0) :
    Article15.SchurStable (NormedSpace.exp ℂ ((H:ℂ) • A)).charpoly := by
  obtain ⟨C,η,hC,hη,hb⟩ := hurwitz_semigroup_bound A hA
  apply Article15.charpoly_schur_of_state_exponential _ (C := C) (q := Real.exp (-(η*H)))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  intro x n i
  apply (Article15.mulVec_component_le_rowNorm _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Matrix.exp_nsmul, ← Real.exp_nat_mul]
  have ht : n • ((H:ℂ) • A) = ((n:ℂ)*(H:ℂ)) • A := by rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  rw [ht, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  convert hb ((n:ℝ)*H) (by positivity) using 2
  ring_nf

/-- Real impulse output of the continuous-time physical realization. -/
def physicalImpulse (A : Matrix ι ι ℂ) (B Cₒ : ι → ℂ) (s : ℝ) : ℝ :=
  (∑ i, Cₒ i * ((NormedSpace.exp ℂ ((s:ℂ) • A)) *ᵥ B) i).re

theorem physicalImpulse_continuous (A : Matrix ι ι ℂ) (B Cₒ : ι → ℂ) :
    Continuous (physicalImpulse A B Cₒ) := by
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have he : Continuous (fun t : ℝ => NormedSpace.exp ℂ ((t:ℂ) • A)) :=
    NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp (he.matrix_mulVec (continuous_const (y := B))))

/-- Both moment integrals for a Hurwitz physical state-space impulse, with
finite explicit bounds, directly from the locations of the continuous poles. -/
theorem hurwitz_physical_moments (A : Matrix ι ι ℂ) (B Cₒ : ι → ℂ) {H : ℝ} (hH : 0 < H)
    (hA : ∀ z : ℂ, A.charpoly.eval z = 0 → z.re < 0) :
    let g := physicalImpulse A B Cₒ
    IntegrableOn g (Ici 0) ∧ IntegrableOn (fun s => (1+s/H)^2 * |g s|) (Ici 0) ∧
    ∃ V η : ℝ, 0 ≤ V ∧ 0 < η ∧ (∫ s in Ici 0, |g s|) ≤ V/η ∧
      (∫ s in Ici 0, (1+s/H)^2 * |g s|) ≤ (V/η)*(1+2/(η*H)+2/(η*H)^2) := by
  obtain ⟨V,η,hV,hη,he⟩ := hurwitz_impulse_bound A B Cₒ hA
  have hm := exponential_moment_bounds hH hη
    (physicalImpulse_continuous A B Cₒ).aestronglyMeasurable he
  exact ⟨hm.1,hm.2.1,V,η,hV,hη,hm.2.2⟩

/-- Complexification maps the real continuous flow to exactly the complex matrix exponential. -/
theorem complexified_flow (A : Matrix ι ι ℝ) (s : ℝ) :
    Complex.ofRealHom.mapMatrix (NormedSpace.exp ℝ (s • A)) =
      NormedSpace.exp ℂ ((s:ℂ) • Complex.ofRealHom.mapMatrix A) := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have he : f (s • A) = (s:ℂ) • f A := by ext i j; simp [f]
  rw [NormedSpace.map_exp ℝ f hc (s • A), he,
    NormedSpace.exp_eq_exp ℝ ℂ (Matrix ι ι ℂ)]

end Joint.CascadeDecay
end
end CombinedSource40

/-! Source module Joint.CascadeCounterexample -/
section CombinedSource41

/-! No single nonzero rational return controller works for the signed, unit-DC
physical family 1/(s+1) + gain s/(s+1)^2 on the phase-zero grid. -/
noncomputable section
namespace Joint.CascadeCounterexample
open Polynomial Filter MeasureTheory Set
open scoped Polynomial BigOperators

def pole (H : ℝ) := Real.exp (-H)

def perturbImpulse (s : ℝ) : ℝ := (1-s) * Real.exp (-s)

def baseImpulse (s : ℝ) : ℝ := Real.exp (-s)

/-- The measured physical impulse of the perturbation integrates to the sampled
step response t exp(-t); the first held coefficient is strictly positive. -/
theorem perturb_bin_integral (a b : ℝ) :
    ∫ s in a..b, perturbImpulse s = b * Real.exp (-b) - a * Real.exp (-a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s * Real.exp (-s))
  · intro s _
    convert (hasDerivAt_id s).mul (Real.hasDerivAt_exp (-s) |>.comp s (hasDerivAt_id s).neg) using 1
    simp [perturbImpulse]; ring
  · exact (show Continuous perturbImpulse by unfold perturbImpulse; fun_prop).intervalIntegrable _ _

private theorem frame_integral (g : ℝ → ℝ) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    CascadeHeld.coeff g H 0 (n+1) = ∫ s in (n:ℝ)*H..((n:ℝ)+1)*H, g s := by
  have hn : (n:ℝ)*H ≤ ((n:ℝ)+1)*H := by nlinarith
  simp only [CascadeHeld.coeff,CascadeHeld.bin,CascadeHeld.edge,add_zero,Nat.cast_succ,
    intervalIntegral.integral_of_le hn,integral_Ico_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]

private theorem exp_frame (H : ℝ) (n : ℕ) : Real.exp (-((n:ℝ)*H)) = (pole H)^n := by
  unfold pole
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Exact incremental impulse weights on the actual hold grid. -/
theorem perturb_taps {H : ℝ} (hH : 0 < H) (n : ℕ) :
    CascadeHeld.coeff perturbImpulse H 0 (n+1) =
      H * ((((n:ℝ)+1)*pole H) - n) * (pole H)^n := by
  rw [frame_integral _ hH n,perturb_bin_integral, ← Nat.cast_succ, exp_frame H (n+1),exp_frame H n,
    Nat.cast_succ,pow_succ]
  ring

theorem first_perturbation_sample {H : ℝ} (hH : 0 < H) :
    CascadeHeld.coeff perturbImpulse H 0 1 = H*Real.exp (-H) ∧
      0 < CascadeHeld.coeff perturbImpulse H 0 1 := by
  have he := perturb_taps hH 0
  simp [pole] at he
  exact ⟨he, he ▸ mul_pos hH (Real.exp_pos _)⟩

private theorem base_taps {H : ℝ} (hH : 0 < H) (n : ℕ) :
    CascadeHeld.coeff baseImpulse H 0 (n+1) = (1-pole H)*(pole H)^n := by
  simpa [CascadeHeld.lagImpulse,baseImpulse,pole] using
    CascadeHistorical.first_order_tap (T:=1) (by norm_num) hH 1 n

def plantDen (H : ℝ) : ℂ[X] := (X - C (pole H : ℂ))^2

def plantNum (H gain : ℝ) : ℂ[X] := C (1 - (pole H:ℂ)) * (X-C (pole H:ℂ)) +
  C ((gain * H * pole H : ℝ):ℂ) * (X-1)

/-- The signed impulse used in the witness family. -/
def signedImpulse (gain : ℝ) (s : ℝ) := baseImpulse s + gain * perturbImpulse s

/-- The physical impulse really belongs to the stable continuous rational
family in the text, at every nonnegative real Laplace argument. -/
theorem continuous_family_laplace (gain : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    IntegrableOn (CascadeHeld.damp σ (signedImpulse gain)) (Ici 0) ∧
      (∫ s in Ici 0, CascadeHeld.damp σ (signedImpulse gain) s) =
        1/(1+σ) + gain*σ/(1+σ)^2 := by
  have hr : 0 < 1+σ := by linarith
  have edge : CascadeHeld.damp σ (signedImpulse gain) = fun s =>
      (1+gain)*CascadeDecay.kernel (1+σ) 0 s - gain*CascadeDecay.kernel (1+σ) 1 s := by
    funext s
    simp only [CascadeHeld.damp,signedImpulse,baseImpulse,perturbImpulse,CascadeDecay.kernel,
      pow_one,pow_zero,one_mul]
    rw [show -((1+σ)*s) = -σ*s + -s by ring, Real.exp_add]
    ring
  have h0 := (CascadeDecay.kernel_integrable hr 0).const_mul (1+gain)
  have h1 := (CascadeDecay.kernel_integrable hr 1).const_mul gain
  rw [edge]
  refine ⟨h0.sub h1, ?_⟩
  rw [integral_sub h0 h1,integral_const_mul,integral_const_mul,
    CascadeDecay.kernel_mass hr 0,CascadeDecay.kernel_mass hr 1]
  norm_num only [Nat.factorial, Nat.cast_one, pow_one, Nat.reduceAdd]
  field_simp [hr.ne']; ring

/-- DC gain is one for every member, regardless of the size of the perturbation. -/
theorem unit_dc (gain : ℝ) : (∫ s in Ici 0, signedImpulse gain s) = 1 := by
  simpa [CascadeHeld.damp] using (continuous_family_laplace gain (show (0:ℝ) ≤ 0 by rfl)).2

/-- The common continuous denominator only vanishes at -1, with no numerator
cancellation when the perturbation coefficient is strictly positive. -/
theorem stable_poles (gain : ℝ) (hg : 0 < gain) :
    (∀ s : ℂ, (1+s)^2=0 ↔ s = -1) ∧ (1+(-1:ℂ))+(gain:ℂ)*(-1) ≠ 0 := by
  constructor
  · intro s; constructor
    · intro h; have hh : 1+s=0 := by simpa using h
      linear_combination hh
    · rintro rfl; norm_num
  · simpa using (show (gain:ℂ) ≠ 0 by exact_mod_cast hg.ne')

private theorem signed_taps {H : ℝ} (hH : 0 < H) (gain : ℝ) (n : ℕ) :
    CascadeHeld.coeff (signedImpulse gain) H 0 (n+1) =
      (1-pole H)*(pole H)^n + gain * (H * ((((n:ℝ)+1)*pole H) - n) * (pole H)^n) := by
  have h₀ : Continuous baseImpulse := by unfold baseImpulse; fun_prop
  have h₁ : Continuous perturbImpulse := by unfold perturbImpulse; fun_prop
  rw [← base_taps hH, ← perturb_taps hH, frame_integral _ hH n,
    frame_integral _ hH n, frame_integral _ hH n]
  unfold signedImpulse
  rw [intervalIntegral.integral_add (h₀.intervalIntegrable _ _)
    ((h₁.intervalIntegrable _ _).const_mul gain),intervalIntegral.integral_const_mul]

/-- The Euler-free rational sampled transfer equals the actual Fourier series
of phase-zero impulse bins at every frequency. -/
theorem sampled_response {H : ℝ} (hH : 0 < H) (gain : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    HasSum (fun n : ℕ => (CascadeHeld.coeff (signedImpulse gain) H 0 n : ℂ)*(z⁻¹)^n)
      ((plantNum H gain).eval z/(plantDen H).eval z) := by
  let p : ℂ := pole H
  let x := z⁻¹
  let q := p*x
  let a := x*((1-p)+(gain:ℂ)*H*p)
  let b := x*(gain:ℂ)*H*(p-1)
  have hp : ‖p‖ < 1 := by
    simp only [p,Complex.norm_real,Real.norm_eq_abs,pole,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hx : ‖x‖ = 1 := by simp [x,hz]
  have hq : ‖q‖ < 1 := by simpa [q,norm_mul,hx] using hp
  have hs := ((hasSum_geometric_of_norm_lt_one hq).mul_left a).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left b)
  have hh : HasSum (fun n : ℕ => (CascadeHeld.coeff (signedImpulse gain) H 0 (n+1):ℂ)*x^(n+1))
      (a*(1-q)⁻¹+b*(q/(1-q)^2)) := by
    convert hs using 1
    ext n
    rw [signed_taps hH]
    simp only [a,b,q,p,Pi.add_apply,Complex.ofReal_add, Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_one,mul_pow,pow_succ]
    ring
  have hf := (hasSum_nat_add_iff (f := fun n : ℕ => (CascadeHeld.coeff (signedImpulse gain) H 0 n : ℂ)*x^n) 1).mp hh
  have hzero : CascadeHeld.coeff (signedImpulse gain) H 0 0 = 0 := by
    simp [CascadeHeld.coeff,CascadeHeld.bin,CascadeHeld.edge]
  simp only [Finset.sum_range_one,hzero,Complex.ofReal_zero,zero_mul,add_zero] at hf
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hzp : z-p ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hz; linarith
  have he : 1-q = (z-p)/z := by dsimp [q,x]; field_simp [hz0]
  convert hf using 1
  simp only [plantNum,plantDen,eval_add,eval_sub,eval_C,eval_mul,eval_pow,eval_X,eval_one,
    Complex.ofReal_mul]
  rw [he]
  change ((1-p)*(z-p)+(gain:ℂ)*H*p*(z-1))/(z-p)^2 = _
  dsimp only [a,b,q,x]
  field_simp [hz0,hzp]; ring

private theorem circle_witness (N : ℂ[X]) (hN : N ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ≠ 1 ∧ N.eval z ≠ 0 := by
  have hf := (Polynomial.finite_setOf_isRoot hN).image Complex.re
  have hn : ¬ Ioo (-1:ℝ) 1 ⊆ Complex.re '' {z | N.IsRoot z} := fun h =>
    (Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)) (hf.subset h)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset_iff_exists_mem_not_mem.mp hn
  obtain ⟨z,hz,hre⟩ := Article15.ScalarGain.exists_unit_with_real_part ⟨hx.1.le,hx.2.le⟩
  refine ⟨z,hz,?_,fun h => hx' ⟨z,h,hre⟩⟩
  intro h; rw [h] at hre; simp at hre; linarith [hx.2]

private theorem large_affine (a b : ℂ) (hb : b ≠ 0) (R : ℝ) :
    ∃ gain : ℝ, 0 < gain ∧ R < ‖a + (gain:ℂ)*b‖ := by
  have hbp := norm_pos_iff.mpr hb
  let gain : ℝ := (|R| + ‖a‖ + 1)/‖b‖
  have hl : 0 < gain := by dsimp [gain]; positivity
  refine ⟨gain,hl,?_⟩
  have ht := norm_sub_le (a + (gain:ℂ)*b) a
  rw [add_sub_cancel_left, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at ht
  have he : gain*‖b‖ = |R| + ‖a‖ + 1 := div_mul_cancel₀ _ hbp.ne'
  linarith [le_abs_self R]

/-- Every nonzero proper rational opened controller N/D is defeated by a member
of this unit-DC family at all sufficiently large whole-frame measurement delays. -/
theorem fixed_controller_eventual_failure {H : ℝ} (hH : 0 < H) (D N : ℂ[X])
    (hD : D ≠ 0) (hN : N ≠ 0) (hproper : N.natDegree ≤ D.natDegree) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ᶠ d : ℕ in atTop,
      ¬ Article15.SchurStable (X^d * (D * plantDen H) - N * plantNum H gain) := by
  obtain ⟨z,hz,hz1,hn⟩ := circle_witness N hN
  let a := N.eval z * ((1-(pole H:ℂ))*(z-(pole H:ℂ)))
  let b := N.eval z * ((H:ℂ)*(pole H:ℂ)*(z-1))
  have hb : b ≠ 0 := by
    dsimp [b]; exact mul_ne_zero hn (mul_ne_zero (mul_ne_zero (by exact_mod_cast hH.ne')
      (by exact_mod_cast (Real.exp_pos (-H)).ne')) (sub_ne_zero.mpr hz1))
  obtain ⟨gain,hgain,hgt⟩ := large_affine a b hb ‖(D * plantDen H).eval z‖
  have hpd : plantDen H ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  refine ⟨gain,hgain,GainConverse.eventually_not_schur_of_strict_excess _ _ (mul_ne_zero hD hpd) ?_ hz ?_⟩
  · have hd : (plantDen H).natDegree = 2 := by simp [plantDen,natDegree_pow]
    have hp : (plantNum H gain).natDegree ≤ 1 := by
      unfold plantNum
      apply natDegree_add_le_of_degree_le
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (natDegree_C_mul_le _ _) (by simpa using (natDegree_X_sub_C (1:ℂ)).le)
    rw [natDegree_mul hD hpd,hd]
    exact natDegree_mul_le.trans (by omega)
  · have he : (N * plantNum H gain).eval z = a + (gain:ℂ)*b := by
      simp only [a,b, plantNum,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one,Complex.ofReal_mul]
      ring
    rwa [he]

end Joint.CascadeCounterexample
end
end CombinedSource41

/-! Source module Joint.CascadeSeries -/
section CombinedSource42

/-! The actual open series connection of two SISO realizations, including both
feedthroughs and every independent internal state. -/
noncomputable section
namespace Joint.CascadeSeries
open Matrix Article15
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- First factor drives the second factor. -/
def state (A : Matrix ι ι ℂ) (C : ι → ℂ) (E : Matrix κ κ ℂ) (B : κ → ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks A 0 (fun i j => B i*C j) E

def input (B : ι → ℂ) (D : ℂ) (b : κ → ℂ) : (ι ⊕ κ) → ℂ := Sum.elim B (D • b)
def output (C : ι → ℂ) (c : κ → ℂ) (d : ℂ) : (ι ⊕ κ) → ℂ := Sum.elim (d • C) c

theorem series_schur (A : Matrix ι ι ℂ) (C : ι → ℂ) (E : Matrix κ κ ℂ) (b : κ → ℂ)
    (hA : SchurStable A.charpoly) (hE : SchurStable E.charpoly) :
    SchurStable (state A C E b).charpoly := by
  intro z hz
  rw [state, Matrix.charpoly_fromBlocks_zero₁₂,Polynomial.eval_mul] at hz
  exact (mul_eq_zero.mp hz).elim (hA z) (hE z)

private theorem harmonic (A : Matrix ι ι ℂ) (b : ι → ℂ) {z : ℂ} (ha : A.charpoly.eval z ≠ 0) :
    A *ᵥ ((z • 1-A)⁻¹ *ᵥ b) + b = z • ((z • 1-A)⁻¹ *ᵥ b) := by
  have hh : (z • (1 : Matrix ι ι ℂ)-A) *ᵥ ((z • 1-A)⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((charpoly_eval A z) ▸ ha)),Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hh
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hh).symm

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem outer_apply (b : κ → ℂ) (C x : ι → ℂ) :
    (fun i j => b i*C j : Matrix κ ι ℂ) *ᵥ x = (dotProduct C x) • b := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,← Finset.mul_sum, mul_assoc]
  ring

/-- The measured-return transfer of the actual block matrices is the product of
the two separate transfers at any frequency regular for both factors. -/
theorem transfer_product (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (E : Matrix κ κ ℂ) (b c : κ → ℂ) (d z : ℂ)
    (ha : A.charpoly.eval z ≠ 0) (he : E.charpoly.eval z ≠ 0) :
    matrixTransfer (state A C E b) (input B D b) (output C c d) (d*D) z =
      matrixTransfer A B C D z * matrixTransfer E b c d z := by
  let X := (z • (1 : Matrix ι ι ℂ) - A)⁻¹ *ᵥ B
  let Y := (z • (1 : Matrix κ κ ℂ) - E)⁻¹ *ᵥ b
  let v := dotProduct C X + D
  let w := Sum.elim X (v • Y)
  let M := state A C E b
  have hX : A *ᵥ X + B = z • X := harmonic A B ha
  have hY : E *ᵥ Y + b = z • Y := harmonic E b he
  have hM : (z • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)- M).det ≠ 0 := by
    rw [← charpoly_eval]
    dsimp only [M, state]
    rw [Matrix.charpoly_fromBlocks_zero₁₂,Polynomial.eval_mul]
    exact mul_ne_zero ha he
  have hstate : M *ᵥ w + input B D b = z • w := by
    ext i
    cases i with
    | inl i =>
      simpa [M,state,w,input,Matrix.fromBlocks_mulVec,Function.comp_def] using congrFun hX i
    | inr i =>
      have hr := congrFun hY i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hr
      simp only [M,state,w,input,Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,
        Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_smul,outer_apply,v]
      change (dotProduct C X)*b i + (E *ᵥ (v • Y)) i + D*b i = z*(v*Y i)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [v]
      linear_combination (dotProduct C X+D)*hr
  have hres : (z • 1 - M)⁻¹ *ᵥ input B D b = w := by
    have hh : (z • 1 - M) *ᵥ w = input B D b := by
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,← hstate]
      abel
    rw [← hh, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]
  change dotProduct (output C c d) ((z • 1-M)⁻¹ *ᵥ input B D b) + d*D = v * (dotProduct c Y + d)
  rw [hres]
  simp only [w,output,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
  change (∑ i, d * C i * X i) + (∑ i, c i * (v * Y i)) + d*D = v * (∑ i, c i * Y i + d)
  have hc : (∑ i, d*C i*X i) = d*dotProduct C X := by simp [dotProduct,Finset.mul_sum,mul_assoc]
  have hv : (∑ i, c i*(v*Y i)) = v*dotProduct c Y := by simp [dotProduct,Finset.mul_sum,mul_left_comm]
  rw [hc,hv]
  dsimp only [v, dotProduct]; ring

/-- The state matrix obtained by closing the actual series through a register
of d samples, including the direct closure for d = 0. -/
def closed (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (E : Matrix κ κ ℂ) (b c : κ → ℂ) (d : ℂ) (lag : ℕ) :=
  Joint.Common.phaseClosure (state A C E b)
    (Matrix.replicateCol Unit (input B D b)) (Matrix.replicateRow Unit (output C c d))
    (Matrix.of (fun (_ _ : Unit) => d*D)) lag

theorem series_closed_schur (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (E : Matrix κ κ ℂ) (b c : κ → ℂ) (d : ℂ)
    (hA : SchurStable A.charpoly) (hE : SchurStable E.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖matrixTransfer A B C D z * matrixTransfer E b c d z‖ ≤ μ)
    (lag : ℕ) : SchurStable (closed A B C D E b c d lag).charpoly := by
  let M := state A C E b
  have hm := series_schur A C E b hA hE
  apply Joint.Common.phaseClosure_schur _ _ _ _ hm hμ _ lag
  intro z hz
  have h := Article15.matrixTransfer_eq_phase_ratio M
    (Matrix.replicateCol Unit (input B D b)) (Matrix.replicateRow Unit (output C c d))
    (Matrix.of (fun (_ _ : Unit) => d*D)) z (C2.GeneralBoundary.boundaryFree_of_schur hm z hz)
  rw [← h]
  change ‖matrixTransfer (state A C E b) (input B D b) (output C c d) (d*D) z‖ ≤ μ
  rw [transfer_product _ _ _ _ _ _ _ _ _ (C2.GeneralBoundary.boundaryFree_of_schur hA z hz)
    (C2.GeneralBoundary.boundaryFree_of_schur hE z hz)]
  exact hb z hz

end Joint.CascadeSeries
end
end CombinedSource42

/-! Source module Joint.CascadeSynthesis -/
section CombinedSource43

/-! From the pulse samples of a finite Schur state system to its true scalar
frequency transfer. The equality is proved on the entire unit circle. -/
namespace Joint.CascadeSynthesis
open Matrix Polynomial CascadeFeedback
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The state-space pulse: direct output at frame zero and propagated input at
all subsequent frames. -/
def pulse (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ) : ℕ → ℂ
  | 0 => D
  | n+1 => dotProduct C ((A^n).mulVec B)

omit [DecidableEq ι] in
/-- Coordinates of a scalar output can be summed against a convergent vector
series without any summability hypothesis on the (finite) output row. -/
private theorem hasSum_row (w : ℕ → ι → ℂ) (W r : ι → ℂ)
    (h : ∀ i, HasSum (fun n => w n i) (W i)) :
    HasSum (fun n => dotProduct r (w n)) (dotProduct r W) :=
  hasSum_sum (fun i _ => (h i).mul_left (r i))

/-- For any finite SISO state realization, its unit-circle resolvent is the
convergent transform of its Markov parameters whenever its state matrix is Schur. -/
theorem pulse_transfer (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (hA : Article15.SchurStable A.charpoly) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ => pulse A B C D n * z⁻¹^n) (Article15.matrixTransfer A B C D z) := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hn := C2.GeneralBoundary.boundaryFree_of_schur hA z hz
  rw [Article15.charpoly_eval] at hn
  let w (n : ℕ) : ι → ℂ := z⁻¹^n • ((A^n).mulVec B)
  let W (i : ι) := ∑' n, w n i
  obtain ⟨V,ρ,hV,hρ,hρ1,hdec⟩ := Article15.state_exponential_of_charpoly_schur A hA
  have hw (i : ι) : HasSum (fun n => w n i) (W i) := by
    apply Summable.hasSum
    apply Summable.of_norm_bounded (g := fun n : ℕ => V * ρ^n * ‖B‖)
      (((summable_geometric_of_lt_one hρ.le hρ1).mul_left V).mul_right ‖B‖)
    intro n
    simpa [w, norm_mul, norm_pow, hz] using hdec B n i
  have hAstep (i : ι) : W i - B i = z⁻¹ * (A.mulVec W) i := by
    have hs := ((hasSum_nat_add_iff' 1).mpr (hw i))
    have he (n : ℕ) : w (n+1) i = z⁻¹ * dotProduct (A i) (w n) := by
      change z⁻¹^(n+1)*((A^(n+1)).mulVec B) i = z⁻¹ * (A.mulVec (w n)) i
      simp only [w, Matrix.mulVec_smul, pow_succ' A, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [pow_succ]; ring
    have hs' := (hasSum_row w W (A i) hw).mul_left z⁻¹
    simpa [w] using hs.unique (hs'.congr_fun fun n => he n)
  have heq : (z • 1 - A).mulVec (z⁻¹ • W) = B := by
    funext i
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Matrix.mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hz0,one_mul]
    linear_combination hAstep i
  have hsolve : (z • 1 - A)⁻¹ *ᵥ B = z⁻¹ • W := by
    rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, pulse, pow_zero, mul_one, Article15.matrixTransfer, hsolve, add_sub_cancel_right]
  have hr := (hasSum_row w W C hw).mul_right z⁻¹
  rw [dotProduct_smul, smul_eq_mul, mul_comm z⁻¹]
  exact hr.congr_fun fun n => by
    simp only [w, dotProduct_smul, smul_eq_mul, pow_succ]; ring

/-- Identification at frame zero and at the propagated impulse samples implies
identification everywhere on the boundary, including the unreduced numerator. -/
theorem plant_phase_transfer (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hA : Article15.SchurStable A.charpoly)
    (b : ℕ → ℝ) (hstate : ∀ n : ℕ, pulse A (fun i => B i ()) (C ()) (D () ()) n = b n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (Article15.phaseNumerator A B C D).eval z / A.charpoly.eval z = response b z⁻¹ := by
  have h := pulse_transfer A (fun i => B i ()) (C ()) (D () ()) hA (z := z) hz
  rw [Article15.matrixTransfer_eq_phase_ratio A B C D z
    (C2.GeneralBoundary.boundaryFree_of_schur hA z hz)] at h
  exact ((h.congr_fun (fun n => by rw [hstate n])).tsum_eq).symm

/-- The measured plant is supplied in finite-dimensional state form. Identifying
its actual impulse samples is sufficient for the no-cancellation polynomial bound;
the frequency transfer, properness, and nominal-controller stability are derived. -/
theorem closed_from_samples (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hA : Article15.SchurStable A.charpoly)
    (b : ℕ → ℝ) (hstate : ∀ n : ℕ, pulse A (fun i => B i ()) (C ()) (D () ()) n = b n)
    {K t : ℝ} (ht : 0 ≤ t) (hbound : ∀ x : ℂ, ‖x‖ = 1 → ‖loop b K t x‖ ≤ 1/2) (d : ℕ) :
    Article15.SchurStable (Article15.closurePolynomial (A.charpoly * controllerDen t)
      ((Polynomial.C (K:ℂ)⁻¹ * Article15.phaseNumerator A B C D) * controllerNum) d) := by
  apply all_delays_schur _ _ hA ((natDegree_C_mul_le _ _).trans
    (Article15.phaseNumerator_natDegree_le A B C D)) ht _ hbound
  intro z hz
  rw [eval_mul, eval_C, ← plant_phase_transfer A B C D hA b hstate hz]
  ring

end
end Joint.CascadeSynthesis
end CombinedSource43

/-! Source module Joint.CascadeZOH -/
section CombinedSource44

/-! Physical zero-order-hold realization of a real, strictly proper plant.
The state and input matrices, phase row, and direct readout are defined from
exp(t A). The identity with the impulse integrals is proved for every tap. -/
namespace Joint.CascadeZOH
open Matrix Set MeasureTheory Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def flow (A : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := NormedSpace.exp ℝ (s • A)
def impulse (A : Matrix ι ι ℝ) (B C : ι → ℝ) (s : ℝ) : ℝ := dotProduct C ((flow A s).mulVec B)
def holdInput (A : Matrix ι ι ℝ) (B : ι → ℝ) (H : ℝ) (i : ι) : ℝ :=
  ∫ s in (0:ℝ)..H, ((flow A s).mulVec B) i

def phaseRow (A : Matrix ι ι ℝ) (C : ι → ℝ) (H θ : ℝ) : ι → ℝ := vecMul C (flow A (θ*H))
def phaseDirect (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H θ : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..θ*H, impulse A B C s

private theorem flow_add (A : Matrix ι ι ℝ) (a b : ℝ) :
    flow A (a+b) = flow A a * flow A b := by
  unfold flow; rw [add_smul]
  exact Matrix.exp_add_of_commute ℝ _ _ (((Commute.refl A).smul_left a).smul_right b)

private theorem flow_nat (A : Matrix ι ι ℝ) (H : ℝ) (n : ℕ) : flow A ((n:ℝ)*H) = flow A H ^ n := by
  induction n with
  | zero => simp [flow, NormedSpace.exp_zero]
  | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul,flow_add,ih,pow_succ]

private theorem flow_cont (A : Matrix ι ι ℝ) : Continuous (flow A) := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private theorem row_held (A : Matrix ι ι ℝ) (B r : ι → ℝ) (H : ℝ) :
    dotProduct r (holdInput A B H) = ∫ s in (0:ℝ)..H, dotProduct r ((flow A s).mulVec B) := by
  have h (i : ι) : Continuous (fun s => r i * ((flow A s).mulVec B) i) :=
    continuous_const.mul ((continuous_apply i).comp ((flow_cont A).matrix_mulVec continuous_const))
  unfold dotProduct holdInput
  rw [intervalIntegral.integral_finset_sum (fun i _ => (h i).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm

private theorem coeff_interval (g : ℝ → ℝ) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (k : ℕ) :
    CascadeHeld.coeff g H θ k = ∫ s in CascadeHeld.edge H θ k..CascadeHeld.edge H θ (k+1), g s := by
  have he : CascadeHeld.edge H θ k ≤ CascadeHeld.edge H θ (k+1) := by
    cases k with
    | zero => simpa [CascadeHeld.edge] using mul_nonneg hθ hH.le
    | succ k => simp only [CascadeHeld.edge,Nat.cast_succ]; nlinarith
  rw [intervalIntegral.integral_of_le he]
  exact setIntegral_congr_set Ico_ae_eq_Ioc

/-- The nonzero-lag Markov parameters of the held state flow integrate the
impulse over exactly one shifted hold interval. -/
theorem markov_succ (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (k : ℕ) :
    dotProduct (phaseRow A C H θ) ((flow A H ^ k).mulVec (holdInput A B H)) =
      CascadeHeld.coeff (impulse A B C) H θ (k+1) := by
  let a := ((k:ℝ)+θ)*H
  have hassoc : flow A (θ*H) * flow A H ^ k = flow A a := by
    rw [← flow_nat, ← flow_add, show θ*H + (k:ℝ)*H = a by dsimp [a]; ring]
  rw [phaseRow, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hassoc, row_held]
  have he (s : ℝ) : dotProduct (vecMul C (flow A a)) ((flow A s).mulVec B) = impulse A B C (a+s) := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, impulse, flow_add]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left, add_zero, coeff_interval _ hH hθ]
  congr 1
  simp only [CascadeHeld.edge, Nat.cast_add, Nat.cast_one, a]; ring

/-- Complex scalar transfer of the real state equations uses the same taps;
no resolvent or impulse matching premise is required. -/
theorem physical_pulse (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (k : ℕ) :
    CascadeSynthesis.pulse (Complex.ofRealHom.mapMatrix (flow A H))
      (fun i => (holdInput A B H i : ℂ)) (fun i => (phaseRow A C H θ i : ℂ)) (phaseDirect A B C H θ) k =
      (CascadeHeld.coeff (impulse A B C) H θ k : ℂ) := by
  cases k with
  | zero =>
    simp [CascadeSynthesis.pulse, phaseDirect, coeff_interval _ hH hθ, CascadeHeld.edge]
  | succ n =>
    rw [CascadeSynthesis.pulse, ← map_pow, ← markov_succ A B C hH hθ]
    simp [RingHom.mapMatrix_apply, dotProduct, Matrix.mulVec]

/-- The measured physical phase transfer on the circle, calculated directly
from the continuous-time plant and the hold. -/
theorem physical_phase_transfer (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (hA : Article15.SchurStable (Complex.ofRealHom.mapMatrix (flow A H)).charpoly)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let F := Complex.ofRealHom.mapMatrix (flow A H)
    let b : Matrix ι Unit ℂ := fun i _ => holdInput A B H i
    let c : Matrix Unit ι ℂ := fun _ i => phaseRow A C H θ i
    let d : Matrix Unit Unit ℂ := fun _ _ => phaseDirect A B C H θ
    (Article15.phaseNumerator F b c d).eval z / F.charpoly.eval z =
      CascadeFeedback.response (CascadeHeld.coeff (impulse A B C) H θ) z⁻¹ := by
  apply CascadeSynthesis.plant_phase_transfer _ _ _ _ hA _ _ hz
  exact physical_pulse A B C hH hθ

/-- Exact frequency norm and all-delay unreduced polynomial conclusion for the
actual physical matrices, using a gain calculated from its impulse response. -/
def PhysicalSynthesis (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H θ : ℝ) : Prop :=
    let K := ∫ s in Ici 0, impulse A B C s
    let L := ∫ s in Ici 0, |impulse A B C s|
    let M := ∫ s in Ici 0, (1+s/H)^2 * |impulse A B C s|
    let t := 16 * Real.sqrt (L*M/K^2)
    let F := Complex.ofRealHom.mapMatrix (flow A H)
    let b : Matrix ι Unit ℂ := fun i _ => holdInput A B H i
    let c : Matrix Unit ι ℂ := fun _ i => phaseRow A C H θ i
    let d : Matrix Unit Unit ℂ := fun _ _ => phaseDirect A B C H θ
    CascadeFeedback.returnNorm (CascadeFeedback.loop (CascadeHeld.coeff (impulse A B C) H θ) K t) = 1/2 ∧
      ∀ ν : ℕ, Article15.SchurStable (Article15.closurePolynomial (F.charpoly * CascadeFeedback.controllerDen t)
        ((Polynomial.C (K:ℂ)⁻¹ * Article15.phaseNumerator F b c d) * CascadeFeedback.controllerNum) ν)

/-- The closed polynomial of this sampled physical plant and the nominal
predictor is Schur for each register length, including zero. The gain and the
phase impulse weights are built directly from the continuous state realization. -/
theorem physical_closed (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    (hA : Article15.SchurStable (Complex.ofRealHom.mapMatrix (flow A H)).charpoly)
    (hg : IntegrableOn (impulse A B C) (Ici 0))
    (hm : IntegrableOn (fun s => (1+s/H)^2 * |impulse A B C s|) (Ici 0))
    (hK : (∫ s in Ici 0, impulse A B C s) ≠ 0) :
    PhysicalSynthesis A B C H θ := by
  obtain ⟨hb,he⟩ := CascadeFeedback.continuous_signed_synthesis hH hθ _ hg hm hK
  exact ⟨he, fun ν => CascadeSynthesis.closed_from_samples _ _ _ _ hA _ (physical_pulse A B C hH hθ)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hb ν⟩

private theorem scalar_impulse_agrees (A : Matrix ι ι ℝ) (B C : ι → ℝ) (s : ℝ) :
    CascadeDecay.physicalImpulse (Complex.ofRealHom.mapMatrix A)
      (fun i => (B i : ℂ)) (fun i => (C i : ℂ)) s = impulse A B C s := by
  unfold CascadeDecay.physicalImpulse
  rw [← CascadeDecay.complexified_flow]
  simp only [impulse, flow, RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Hurwitz poles of the continuous physical state matrix supply both sampled
stability and weighted absolute integrability of the actual impulse. -/
theorem hurwitz_physical_data (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H : ℝ} (hH : 0 < H)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    Article15.SchurStable (Complex.ofRealHom.mapMatrix (flow A H)).charpoly ∧
      IntegrableOn (impulse A B C) (Ici 0) ∧
      IntegrableOn (fun s => (1+s/H)^2 * |impulse A B C s|) (Ici 0) := by
  have hid : CascadeDecay.physicalImpulse (Complex.ofRealHom.mapMatrix A)
        (fun i => (B i : ℂ)) (fun i => (C i : ℂ)) = impulse A B C := by
    funext s; exact scalar_impulse_agrees A B C s
  have he := CascadeDecay.hurwitz_physical_moments (Complex.ofRealHom.mapMatrix A)
      (fun i => (B i : ℂ)) (fun i => (C i : ℂ)) hH hA
  dsimp only at he
  rw [hid] at he
  exact ⟨CascadeDecay.complexified_flow A H ▸ CascadeDecay.hurwitz_sampled_schur _ hH hA, he.1,he.2.1⟩

/-- The unified physical theorem. Besides a nonzero DC mass, the only plant
hypothesis is the continuous Hurwitz condition. All orders and phases are allowed. -/
theorem hurwitz_synthesis (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hK : (∫ s in Ici 0, impulse A B C s) ≠ 0) : PhysicalSynthesis A B C H θ := by
  obtain ⟨hs,hg,hm⟩ := hurwitz_physical_data A B C hH hA
  exact physical_closed A B C hH hθ hs hg hm hK

private theorem impulse_derivative (A : Matrix ι ι ℝ) (X C : ι → ℝ) (s : ℝ) :
    HasDerivAt (impulse A X C) (impulse A (A.mulVec X) C s) s := by
  have hd : HasDerivAt (flow A) (flow A s * A) s := by
    letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
    letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
    exact hasDerivAt_exp_smul_const A s
  have hc (i j : ι) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  change HasDerivAt _ (dotProduct C ((flow A s).mulVec (A.mulVec X))) _
  rw [Matrix.mulVec_mulVec]
  unfold impulse dotProduct Matrix.mulVec
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_sum (fun j _ => (hc i j).mul_const (X j))

private theorem impulse_tendsto_zero (A : Matrix ι ι ℝ) (X C : ι → ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    Tendsto (impulse A X C) atTop (𝓝 0) := by
  obtain ⟨V,η,hV,hη,hb⟩ := CascadeDecay.hurwitz_impulse_bound (Complex.ofRealHom.mapMatrix A)
      (fun i => (X i : ℂ)) (fun i => (C i : ℂ)) hA
  apply squeeze_zero_norm' (a := fun s : ℝ => V*Real.exp (-(η*s)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [Real.norm_eq_abs, ← scalar_impulse_agrees]
    exact hb s hs
  · have hlim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hη).mpr tendsto_id))
    simpa using hlim.const_mul V

/-- The continuous impulse mass agrees with the output of the static plant
equations. This includes every finite-dimensional strictly proper Hurwitz plant. -/
theorem dc_from_steady_state (A : Matrix ι ι ℝ) (B C X : ι → ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hX : A.mulVec X = -B) : (∫ s in Ici 0, impulse A B C s) = dotProduct C X := by
  have hd (s : ℝ) : HasDerivAt (impulse A (-X) C) (impulse A B C s) s := by
    have h := impulse_derivative A (-X) C s
    simpa only [Matrix.mulVec_neg, hX, neg_neg] using h
  have hg := (hurwitz_physical_data A B C (H:=1) (by norm_num) hA).2.1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s)
    (hg.mono_set Ioi_subset_Ici_self) (impulse_tendsto_zero A (-X) C hA)
  rw [integral_Ici_eq_integral_Ioi, h]
  simp [impulse,flow,NormedSpace.exp_zero]

/-- DC gain expressed by the usual continuous-time state-space formula. -/
theorem dc_integral_eq_resolvent (A : Matrix ι ι ℝ) (B C : ι → ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    (∫ s in Ici 0, impulse A B C s) = -dotProduct C (A⁻¹.mulVec B) := by
  have hn : A.det ≠ 0 := by
    intro hzero
    have he : (Complex.ofRealHom.mapMatrix A).charpoly.eval 0 = 0 := by
      rw [Article15.charpoly_eval, zero_smul, zero_sub, Matrix.det_neg,
        ← Complex.ofRealHom.map_det A, hzero, map_zero, mul_zero]
    exact (lt_irrefl (0:ℝ)) (hA 0 he)
  have he : A.mulVec (-(A⁻¹.mulVec B)) = -B := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
  simpa only [dotProduct_neg] using dc_from_steady_state A B C _ hA he

/-- The nonzero-gain hypothesis may be read directly from the usual state-space
DC formula; no improper integral needs to be evaluated to test it. -/
theorem hurwitz_synthesis_of_dc_gain (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hK : -dotProduct C (A⁻¹.mulVec B) ≠ 0) : PhysicalSynthesis A B C H θ :=
  hurwitz_synthesis A B C hH hθ hA ((dc_integral_eq_resolvent A B C hA).trans_ne hK)

end
end Joint.CascadeZOH
end CombinedSource44

/-! Source module Joint.Transport -/
section CombinedSource45

/-! Real transport before the slow sampler. The negative-time output is an arbitrary
pointwise history. The sampled realization stores actual phase values and the
continuous transport state is estimated on its entire moving time window. -/
namespace Joint.Transport
noncomputable section

def frameLag (H τ : ℝ) : ℕ := ⌈τ / H⌉₊
def phase (H τ : ℝ) : ℝ := (frameLag H τ : ℝ) - τ / H

theorem phase_mem {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) :
    0 ≤ phase H τ ∧ phase H τ < 1 := by
  unfold phase frameLag
  exact ⟨sub_nonneg.mpr (Nat.le_ceil _), by linarith [Nat.ceil_lt_add_one (div_nonneg hτ hH.le)]⟩

theorem sample_time {H : ℝ} (hH : 0 < H) (τ : ℝ) (k : ℕ) :
    (k : ℝ) * H - τ = ((k : ℝ) - frameLag H τ + phase H τ) * H := by
  unfold phase
  field_simp [hH.ne']
  ring

theorem zero_lag {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) :
    frameLag H τ = 0 ↔ τ = 0 := by
  rw [frameLag, Nat.ceil_eq_zero, div_le_iff₀ hH, zero_mul]
  exact ⟨fun h => le_antisymm h hτ, fun h => h.le⟩

theorem zero_lag_phase {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) (h : frameLag H τ = 0) :
    phase H τ = 0 := by
  have := (zero_lag hH hτ).mp h
  subst τ
  simp [phase, frameLag]

theorem reads_initial_history {H : ℝ} (hH : 0 < H) (τ : ℝ) (k : ℕ) :
    (k : ℝ) * H - τ < 0 ↔ k < frameLag H τ := by
  rw [frameLag, Nat.lt_ceil, lt_div_iff₀ hH, sub_neg]

/-- Slot zero holds the most recent past frame's phase value. -/
def packet {Y : Type*} (v : ℝ → Y) (H θ : ℝ) (ν k : ℕ) (i : Fin ν) : Y :=
  v (((k : ℝ) - i.val - 1 + θ) * H)

theorem packet_push {Y : Type*} (v : ℝ → Y) (H θ : ℝ) (ν k : ℕ) :
    packet v H θ (ν + 1) (k + 1) 0 = v (((k : ℝ) + θ) * H) := by
  unfold packet; congr 1; push_cast; simp

theorem packet_shift {Y : Type*} (v : ℝ → Y) (H θ : ℝ) (ν k : ℕ) (i : Fin ν) :
    packet v H θ (ν + 1) (k + 1) i.succ = packet v H θ (ν + 1) k i.castSucc := by
  unfold packet; congr 1; simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]; ring

theorem packet_read {Y : Type*} (v : ℝ → Y) {H τ : ℝ} (hH : 0 < H) {ν : ℕ}
    (hlag : frameLag H τ = ν + 1) (k : ℕ) :
    packet v H (phase H τ) (ν + 1) k (Fin.last ν) = v ((k : ℝ) * H - τ) := by
  rw [sample_time hH τ k, hlag]; unfold packet; congr 1; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring

theorem initial_slot_time {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) (i : Fin (frameLag H τ)) :
    -τ ≤ (-(i.val : ℝ) - 1 + phase H τ) * H ∧ (-(i.val : ℝ) - 1 + phase H τ) * H < 0 := by
  have hi : (i.val : ℝ) + 1 ≤ frameLag H τ := by exact_mod_cast i.isLt
  have hθ := (phase_mem hH hτ).2
  have heq := sample_time hH τ 0
  simp only [Nat.cast_zero, zero_mul, zero_sub] at heq
  constructor
  · rw [heq]; apply mul_le_mul_of_nonneg_right _ hH.le; linarith
  · apply mul_neg_of_neg_of_pos _ hH
    have hnon : 0 ≤ (i.val : ℝ) := by positivity
    linarith

theorem initial_packet_bound {Y : Type*} [SeminormedAddCommGroup Y] (v : ℝ → Y) {H τ B : ℝ}
    (hH : 0 < H) (hτ : 0 ≤ τ) (hist : ∀ s, -τ ≤ s → s < 0 → ‖v s‖ ≤ B)
    (i : Fin (frameLag H τ)) : ‖packet v H (phase H τ) (frameLag H τ) 0 i‖ ≤ B := by
  simpa [packet] using hist _ (initial_slot_time hH hτ i).1 (initial_slot_time hH hτ i).2

/-- A Schur frame rate with a bound uniform in phase implies physical-time exponential decay. -/
theorem frame_to_continuous {Y : Type*} [SeminormedAddCommGroup Y] (v : ℝ → Y) {H ρ K : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hr : ρ < 1) (hK : 0 ≤ K)
    (hframe : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 → ‖v (((k : ℝ) + θ) * H)‖ ≤ K * ρ ^ k)
    {t : ℝ} (ht : 0 ≤ t) : ‖v t‖ ≤ (K * Real.exp (-Real.log ρ)) * Real.exp ((Real.log ρ / H) * t) := by
  let k := ⌊t/H⌋₊
  have hk : (k : ℝ) ≤ t/H := Nat.floor_le (div_nonneg ht hH.le)
  have hk' : t/H < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := hframe k (t/H - k) (by linarith) (by linarith)
  have ht' : ((k : ℝ) + (t/H - k)) * H = t := by field_simp; ring
  rw [ht'] at h
  have hex : (k : ℝ) * Real.log ρ ≤ (-Real.log ρ) + (Real.log ρ/H)*t := by
    have hb := mul_le_mul_of_nonpos_right (show t/H - 1 ≤ (k : ℝ) by linarith) (Real.log_neg hρ hr).le
    convert hb using 1; ring
  calc ‖v t‖ ≤ K * ρ ^ k := h
       _ = K * Real.exp ((k : ℝ) * Real.log ρ) := by rw [Real.exp_nat_mul, Real.exp_log hρ]
       _ ≤ K * Real.exp ((-Real.log ρ) + (Real.log ρ/H)*t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) hK
       _ = _ := by rw [Real.exp_add]; ring

/-- Every point of the channel contents obeys the same exponential estimate, including
those picked from the arbitrary pointwise history during the first τ units of time. -/
theorem window_decay {Y : Type*} [SeminormedAddCommGroup Y] (v : ℝ → Y) {τ a B M : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hist : ∀ s, -τ ≤ s → s < 0 → ‖v s‖ ≤ B)
    (future : ∀ s, 0 ≤ s → ‖v s‖ ≤ M * Real.exp (-a*s))
    {t u : ℝ} (ht : 0 ≤ t) (_hu : 0 ≤ u) (huτ : u ≤ τ) :
    ‖v (t-u)‖ ≤ max B M * Real.exp (a*τ) * Real.exp (-a*t) := by
  rw [mul_assoc, ← Real.exp_add]
  by_cases hs : t-u < 0
  · have h1 : 1 ≤ Real.exp (a*τ + -a*t) := by rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ha (show 0 ≤ τ-t by linarith)]
    exact (hist _ (by linarith) hs).trans ((le_max_left B M).trans (le_mul_of_one_le_right (hB.trans (le_max_left B M)) h1))
  · apply (future _ (le_of_not_gt hs)).trans
    apply mul_le_mul (le_max_right B M) _ (Real.exp_pos _).le (hB.trans (le_max_left B M))
    apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ha (sub_nonneg.mpr huτ)]

/-- Assemble the entire physical trace using each frame's actual phase output. -/
def traceFromFrames {Y : Type*} (H : ℝ) (past : ℝ → Y) (future : ℕ → ℝ → Y) (t : ℝ) : Y :=
  if t < 0 then past t else future ⌊t / H⌋₊ (t / H - ⌊t / H⌋₊)

theorem trace_negative {Y : Type*} (H : ℝ) (past : ℝ → Y) (future : ℕ → ℝ → Y)
    {t : ℝ} (ht : t < 0) : traceFromFrames H past future t = past t := by
  simp [traceFromFrames, ht]

theorem trace_phase {Y : Type*} {H : ℝ} (hH : 0 < H) (past : ℝ → Y) (future : ℕ → ℝ → Y)
    (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    traceFromFrames H past future (((k : ℝ) + θ) * H) = future k θ := by
  have ha : 0 ≤ (k : ℝ) + θ := by positivity
  have ht := mul_nonneg ha hH.le
  have hf : ⌊(k : ℝ) + θ⌋₊ = k := (Nat.floor_eq_iff ha).mpr ⟨by linarith, by linarith⟩
  simp [traceFromFrames, not_lt_of_ge ht, mul_div_cancel_right₀ _ hH.ne', hf]

/-- At time zero all stored slots come from the supplied transport history. -/
theorem packet_initializes {Y : Type*} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (past : ℝ → Y) (future : ℕ → ℝ → Y) (i : Fin (frameLag H τ)) :
    packet (traceFromFrames H past future) H (phase H τ) (frameLag H τ) 0 i =
      packet past H (phase H τ) (frameLag H τ) 0 i := by
  simp only [packet, Nat.cast_zero, zero_sub]
  exact trace_negative _ _ _ (initial_slot_time hH hτ i).2

/-- Delay at a slow sampling instant, written directly against the physical history
or the appropriate original real phase in a previous held frame. -/
theorem transport_sample {Y : Type*} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (past : ℝ → Y) (future : ℕ → ℝ → Y) (k : ℕ) :
    traceFromFrames H past future ((k : ℝ)*H-τ) =
      if k < frameLag H τ then past ((k : ℝ)*H-τ)
      else future (k-frameLag H τ) (phase H τ) := by
  by_cases hk : k < frameLag H τ
  · rw [if_pos hk, trace_negative _ _ _ ((reads_initial_history hH τ k).mpr hk)]
  · rw [if_neg hk, sample_time hH τ k, ← Nat.cast_sub (le_of_not_gt hk)]
    exact trace_phase hH past future _ (phase_mem hH hτ).1 (phase_mem hH hτ).2

def startState {σ Y : Type*} (physical : σ → Y) (past : ℝ → Y) (H τ : ℝ) :
    σ ⊕ Fin (frameLag H τ) → Y :=
  Sum.elim physical (packet past H (phase H τ) (frameLag H τ) 0)

theorem startState_bound {σ Y : Type*} [Fintype σ] [SeminormedAddCommGroup Y] (physical : σ → Y)
    (past : ℝ → Y) {H τ B : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (hist : ∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) :
    ‖startState physical past H τ‖ ≤ max ‖physical‖ B := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg physical).trans (le_max_left _ _))).mpr
  intro i
  cases i with
  | inl i => exact (norm_le_pi_norm physical i).trans (le_max_left _ _)
  | inr i => exact (initial_packet_bound past hH hτ hist i).trans (le_max_right _ _)
end
end Joint.Transport
end CombinedSource45

/-! Source module Joint.CascadeDesign -/
section CombinedSource46

/-! Full sampled predictor closed around an actual real continuous plant.
The first state group is the four nominal registers, the second is the physical
plant, and the remaining registers implement the selected output delay. -/
noncomputable section
namespace Joint.CascadeDesign
open Set MeasureTheory Article15
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitInput (q : ℂ) : Fin 4 → ℂ := fun i => CascadeCircuit.input q i ()
def unitRow (q : ℂ) : Fin 4 → ℂ := CascadeCircuit.command q ()
def heldB (A : Matrix ι ι ℝ) (B : ι → ℝ) (H : ℝ) : ι → ℂ := fun i => CascadeZOH.holdInput A B H i
def heldC (A : Matrix ι ι ℝ) (C : ι → ℝ) (H θ : ℝ) : ι → ℂ := fun i => CascadeZOH.phaseRow A C H θ i

def closed (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H θ K t : ℝ) (d : ℕ) :=
  let q := CascadeCircuit.qGain t
  CascadeSeries.closed (CascadeCircuit.state q) (unitInput q) (unitRow q) (CascadeCircuit.direct q () ())
    (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H))
    ((K:ℂ)⁻¹ • heldB A B H) (heldC A C H θ)
    ((K:ℂ)⁻¹ * (CascadeZOH.phaseDirect A B C H θ:ℂ)) d

private theorem scale_input (E : Matrix ι ι ℂ) (b c : ι → ℂ) (d a z : ℂ) :
    matrixTransfer E (a • b) c (a*d) z = a*matrixTransfer E b c d z := by
  simp [matrixTransfer, Matrix.mulVec_smul,dotProduct_smul,mul_add]

/-- Actual normalized command and physical plant product, with nonzero and
zero frequency handled by the same state-space computation. -/
theorem circuit_plant_product (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ K t : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let q := CascadeCircuit.qGain t
    matrixTransfer (CascadeCircuit.state q) (unitInput q) (unitRow q) (CascadeCircuit.direct q () ()) z *
    matrixTransfer (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)) ((K:ℂ)⁻¹ • heldB A B H)
      (heldC A C H θ) ((K:ℂ)⁻¹ * (CascadeZOH.phaseDirect A B C H θ:ℂ)) z =
      CascadeFeedback.loop (CascadeHeld.coeff (CascadeZOH.impulse A B C) H θ) K t z⁻¹ := by
  dsimp only
  have hp := CascadeZOH.physical_phase_transfer A B C hH hθ hF hz
  dsimp only at hp
  let E := Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)
  have he : matrixTransfer E (heldB A B H) (heldC A C H θ) (CascadeZOH.phaseDirect A B C H θ) z =
      CascadeFeedback.response (CascadeHeld.coeff (CascadeZOH.impulse A B C) H θ) z⁻¹ := by
    exact (matrixTransfer_eq_phase_ratio E (fun i (_ : Unit) => heldB A B H i)
      (fun (_ : Unit) i => heldC A C H θ i) (fun (_ _ : Unit) => (CascadeZOH.phaseDirect A B C H θ:ℂ))
      z (C2.GeneralBoundary.boundaryFree_of_schur hF z hz)).trans hp
  change matrixTransfer _ (unitInput _) (unitRow _) _ z *
    matrixTransfer E ((K:ℂ)⁻¹ • heldB A B H) (heldC A C H θ) _ z = _
  rw [scale_input, he]
  have hc := CascadeCircuit.normalized_transfer ht hz
  change matrixTransfer _ (unitInput _) (unitRow _) _ z = _ at hc
  rw [hc]
  unfold CascadeFeedback.loop
  ring


def openState (A : Matrix ι ι ℝ) (B : ι → ℝ) (H K t : ℝ) :=
  CascadeSeries.state (CascadeCircuit.state (CascadeCircuit.qGain t)) (unitRow (CascadeCircuit.qGain t))
    (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)) ((K:ℂ)⁻¹ • heldB A B H)

def openInput (A : Matrix ι ι ℝ) (B : ι → ℝ) (H K t : ℝ) :=
  Matrix.replicateCol Unit (CascadeSeries.input (unitInput (CascadeCircuit.qGain t))
    (CascadeCircuit.direct (CascadeCircuit.qGain t) () ()) ((K:ℂ)⁻¹ • heldB A B H))

def openRow (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H θ K t : ℝ) :=
  Matrix.replicateRow Unit (CascadeSeries.output (unitRow (CascadeCircuit.qGain t))
    (heldC A C H θ) ((K:ℂ)⁻¹ * (CascadeZOH.phaseDirect A B C H θ:ℂ)))

def openDirect (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H θ K t : ℝ) :=
  Matrix.of (fun (_ _ : Unit) => ((K:ℂ)⁻¹ * (CascadeZOH.phaseDirect A B C H θ:ℂ)) *
    CascadeCircuit.direct (CascadeCircuit.qGain t) () ())

theorem open_schur (A : Matrix ι ι ℝ) (B : ι → ℝ) (H K : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly) :
    SchurStable (openState A B H K t).charpoly :=
  CascadeSeries.series_schur _ _ _ _ (CascadeCircuit.state_schur ht) hF

theorem open_ratio (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ K t : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let M := openState A B H K t
    (phaseNumerator M (openInput A B H K t) (openRow A B C H θ K t) (openDirect A B C H θ K t)).eval z /
      M.charpoly.eval z = CascadeFeedback.loop (CascadeHeld.coeff (CascadeZOH.impulse A B C) H θ) K t z⁻¹ := by
  dsimp only
  rw [← matrixTransfer_eq_phase_ratio _ _ _ _ _ (C2.GeneralBoundary.boundaryFree_of_schur (open_schur A B H K ht hF) z hz)]
  apply Eq.trans (CascadeSeries.transfer_product _ _ _ _ _ _ _ _ _
    (C2.GeneralBoundary.boundaryFree_of_schur (CascadeCircuit.state_schur ht) z hz)
    (C2.GeneralBoundary.boundaryFree_of_schur hF z hz))
  exact circuit_plant_product A B C hH hθ ht hF hz

theorem dc_open_ratio (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ K t : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly)
    (hg : IntegrableOn (CascadeZOH.impulse A B C) (Ici 0))
    (hK : (∫ s in Ici 0, CascadeZOH.impulse A B C s) = K) (hn : K ≠ 0) :
    let M := openState A B H K t
    (phaseNumerator M (openInput A B H K t) (openRow A B C H θ K t) (openDirect A B C H θ K t)).eval 1 /
      M.charpoly.eval 1 = 1/2 := by
  dsimp only
  rw [open_ratio (K:=K) (z:=1) A B C hH hθ ht hF (by simp), inv_one]
  exact CascadeFeedback.loop_one (hK ▸ CascadeHeld.coeff_hasSum hH hθ _ hg) hn t

/-- Every state of the literal series and return register is accounted for.
The input bound is on the physical held-impulse return. -/
theorem full_schur_from_gain (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H θ K t : ℝ} (hH : 0 < H)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly)
    (hb : ∀ x : ℂ, ‖x‖ = 1 → ‖CascadeFeedback.loop
      (CascadeHeld.coeff (CascadeZOH.impulse A B C) H θ) K t x‖ ≤ 1/2)
    (d : ℕ) : SchurStable (closed A B C H θ K t d).charpoly := by
  apply CascadeSeries.series_closed_schur _ _ _ _ _ _ _ _ (CascadeCircuit.state_schur ht) hF
    (show (1/2:ℝ)<1 by norm_num) _ d
  intro z hz
  rw [circuit_plant_product A B C hH hθ ht hF hz]
  exact hb z⁻¹ (by simp [hz])

/-- At every finite real output delay the full physical retained state has an
exponential bound. The only plant conditions are Hurwitz and nonzero DC gain. -/
theorem signed_all_real_delays (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H τ : ℝ} (hH : 0 < H)
    (hτ : 0 ≤ τ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hK : (∫ s in Ici 0, CascadeZOH.impulse A B C s) ≠ 0) :
    let g := CascadeZOH.impulse A B C
    let K := ∫ s in Ici 0, g s
    let t := 16 * Real.sqrt ((∫ s in Ici 0, |g s|) * (∫ s in Ici 0, (1+s/H)^2*|g s|)/K^2)
    Joint.Common.ExponentiallyStable (closed A B C H (Transport.phase H τ) K t (Transport.frameLag H τ)) := by
  dsimp only
  obtain ⟨hs,hg,hm⟩ := CascadeZOH.hurwitz_physical_data A B C hH hA
  have hphase := (Transport.phase_mem hH hτ).1
  obtain ⟨hb,_⟩ := CascadeFeedback.continuous_signed_synthesis hH hphase _ hg hm hK
  apply state_exponential_of_charpoly_schur
  exact full_schur_from_gain A B C hH hphase (by positivity) hs hb _

/-- All positive-impulse stable physical realizations instead use t = 0 (a = 1/5). -/
theorem positive_all_real_delays (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H τ : ℝ} (hH : 0 < H)
    (hτ : 0 ≤ τ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hpos : ∀ s ∈ Ici 0, 0 ≤ CascadeZOH.impulse A B C s) (hK : 0 < ∫ s in Ici 0, CascadeZOH.impulse A B C s) :
    Joint.Common.ExponentiallyStable (closed A B C H (Transport.phase H τ)
      (∫ s in Ici 0, CascadeZOH.impulse A B C s) 0 (Transport.frameLag H τ)) := by
  obtain ⟨hs,hg,_⟩ := CascadeZOH.hurwitz_physical_data A B C hH hA
  have hphase := (Transport.phase_mem hH hτ).1
  obtain ⟨hb,_⟩ := CascadeFeedback.continuous_positive_synthesis hH hphase _ hg hpos hK
  apply state_exponential_of_charpoly_schur
  exact full_schur_from_gain A B C hH hphase le_rfl hs hb _

end Joint.CascadeDesign
end
end CombinedSource46

/-! Source module Joint.TransportSchur -/
section CombinedSource47

/-! Passage from a retained Schur realization to exponential stability of the
physical output and of the complete continuous transport channel. -/
namespace Joint.Transport
open scoped BigOperators
noncomputable section

/-- Uniform bound for all phases on a compact hold interval. -/
theorem continuous_phase_envelope {ι : Type*} [Fintype ι] (row : ι → ℝ → ℂ)
    (hc : ∀ i, ContinuousOn (row i) (Set.Icc 0 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ ∈ Set.Icc (0:ℝ) 1, (∑ i, ‖row i θ‖) ≤ L := by
  let f : ℝ → ℝ := fun θ => ∑ i, ‖row i θ‖
  have hf : ContinuousOn f (Set.Icc 0 1) := continuousOn_finset_sum _ (fun i _ => (hc i).norm)
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf
  exact ⟨f y, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun θ hθ => hmax hθ⟩

/-- The order-n held integrator's physical output row. The vectors `x i` and
`u` are the frame-linear readouts of the initial derivatives and the command. -/
def chainHoldRow {ι : Type*} (n : ℕ) (H K : ℝ) (x : Fin n → ι → ℂ) (u : ι → ℂ)
    (j : ι) (θ : ℝ) : ℂ :=
  (∑ i : Fin n, x i j * ((θ * H : ℝ) : ℂ)^i.val / (i.val.factorial : ℂ)) +
    K * u j * ((θ * H : ℝ) : ℂ)^n / (n.factorial : ℂ)

theorem chainHoldRow_continuous {ι : Type*} (n : ℕ) (H K : ℝ)
    (x : Fin n → ι → ℂ) (u : ι → ℂ) (j : ι) : Continuous (chainHoldRow n H K x u j) := by
  unfold chainHoldRow
  fun_prop

/-- For any finite Schur frame realization and continuous within-frame readout,
the complete moving channel window decays. The constants are independent of
the finite initial state and of the arbitrary bounded initial history. -/
theorem schur_transport_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hs : Article15.SchurStable A.charpoly)
    {H τ : ℝ} (hH : 0 < H) (_hτ : 0 ≤ τ) (row : ι → ℝ → ℂ)
    (hc : ∀ i, ContinuousOn (row i) (Set.Icc 0 1)) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (x : ι → ℂ) (B : ℝ) (v : ℝ → ℂ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖v s‖ ≤ B) →
      (∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
        v (((k : ℝ) + θ) * H) = ∑ i, row i θ * ((A ^ k).mulVec x) i) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖v (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖x‖ B := by
  obtain ⟨C, ρ, hC, hρ, hr, hstate⟩ := Article15.state_exponential_of_charpoly_schur A hs
  obtain ⟨L, hL, hrow⟩ := continuous_phase_envelope row hc
  let D := L * C * Real.exp (-Real.log ρ)
  let a := -(Real.log ρ / H)
  have ha : 0 < a := neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hρ hr) hH)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmaxD : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 D * Real.exp (a*τ), a, mul_pos hmaxD (Real.exp_pos _), ha, ?_⟩
  intro x B v hB hist hv t u ht hu huτ
  have hframe (k : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
      ‖v (((k : ℝ) + θ) * H)‖ ≤ (L * C * ‖x‖) * ρ ^ k := by
    rw [hv k θ h0 h1]
    calc ‖∑ i, row i θ * ((A ^ k).mulVec x) i‖
        ≤ ∑ i, ‖row i θ * ((A ^ k).mulVec x) i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖row i θ‖ * (C * ρ^k * ‖x‖) := by
        apply Finset.sum_le_sum; intro i _; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hstate x k i) (norm_nonneg _)
      _ = (∑ i, ‖row i θ‖) * (C * ρ^k * ‖x‖) := (Finset.sum_mul ..).symm
      _ ≤ L * (C * ρ^k * ‖x‖) := mul_le_mul_of_nonneg_right (hrow θ ⟨h0,h1.le⟩) (by positivity)
      _ = _ := by ring
  have hcont (s : ℝ) (hs : 0 ≤ s) : ‖v s‖ ≤ D * ‖x‖ * Real.exp (-a*s) := by
    convert frame_to_continuous v hH hρ hr (show 0 ≤ L * C * ‖x‖ by positivity) hframe hs using 1
    dsimp [D, a]; rw [neg_neg]; ring
  have hz : max B (D * ‖x‖) ≤ max 1 D * max ‖x‖ B := by
    apply max_le
    · calc B ≤ 1 * max ‖x‖ B := by simp
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg x).trans (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hmaxD.le
  calc ‖v (t-u)‖ ≤ max B (D * ‖x‖) * Real.exp (a*τ) * Real.exp (-a*t) :=
          window_decay v ha.le hB hist hcont ht hu huτ
       _ ≤ (max 1 D * max ‖x‖ B) * Real.exp (a*τ) * Real.exp (-a*t) := by gcongr
       _ = _ := by ring

/-- Physical held integrator output specialized to its Taylor readout. -/
theorem chain_schur_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hs : Article15.SchurStable A.charpoly)
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) (n : ℕ) (K : ℝ)
    (derivative : Fin n → ι → ℂ) (command : ι → ℂ) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (x : ι → ℂ) (B : ℝ) (v : ℝ → ℂ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖v s‖ ≤ B) →
      (∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
        v (((k : ℝ) + θ) * H) = ∑ i, chainHoldRow n H K derivative command i θ * ((A ^ k).mulVec x) i) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖v (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖x‖ B :=
  schur_transport_stability A hs hH hτ _ fun i => (chainHoldRow_continuous n H K derivative command i).continuousOn
/-- The locally retained state initialized with the true pointwise history is
the only dependence of subsequent frames on that history. -/
def closedTrace {σ : Type*} [Fintype σ] [DecidableEq σ] (H τ : ℝ)
    (A : Matrix (σ ⊕ Fin (frameLag H τ)) (σ ⊕ Fin (frameLag H τ)) ℂ)
    (row : (σ ⊕ Fin (frameLag H τ)) → ℝ → ℂ) (physical : σ → ℂ) (past : ℝ → ℂ) : ℝ → ℂ :=
  traceFromFrames H past fun k θ =>
    ∑ i, row i θ * ((A ^ k).mulVec (startState physical past H τ)) i

/-- Operator estimate in the product of the finite physical-state norm and
the supremum norm of the complete initial pointwise history. It applies also
at u=0 (the current physical output) and u=τ (the arriving measurement). -/
theorem closedTrace_decay {σ : Type*} [Fintype σ] [DecidableEq σ] {H τ : ℝ}
    (hH : 0 < H) (hτ : 0 ≤ τ)
    (A : Matrix (σ ⊕ Fin (frameLag H τ)) (σ ⊕ Fin (frameLag H τ)) ℂ)
    (hs : Article15.SchurStable A.charpoly) (row : (σ ⊕ Fin (frameLag H τ)) → ℝ → ℂ)
    (hc : ∀ i, ContinuousOn (row i) (Set.Icc 0 1)) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : σ → ℂ) (past : ℝ → ℂ) (B : ℝ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖closedTrace H τ A row physical past (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖physical‖ B := by
  obtain ⟨M,a,hM,ha,h⟩ := schur_transport_stability A hs hH hτ row hc
  refine ⟨M,a,hM,ha,?_⟩
  intro physical past B hB hist t u ht hu huτ
  have hh : ∀ s, -τ ≤ s → s < 0 → ‖closedTrace H τ A row physical past s‖ ≤ B := by
    intro s h0 h1
    unfold closedTrace
    rw [trace_negative _ _ _ h1]
    exact hist s h0 h1
  apply (h (startState physical past H τ) B _ hB hh
    (fun k _ h0 h1 => trace_phase hH _ _ k h0 h1) t u ht hu huτ).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM.le (Real.exp_pos _).le)
  exact max_le (startState_bound physical past hH hτ hist) (le_max_right _ _)
end
end Joint.Transport
end CombinedSource47

/-! Source module Joint.CascadeTransport -/
section CombinedSource48

/-! Within-frame reconstruction for an arbitrary finite-dimensional continuous
plant under a held command. The plant and the constant command are a single
autonomous augmented flow during each hold. -/
noncomputable section
namespace Joint.CascadeTransport
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Row at phase θ. S reads the continuous plant state and the held command
from the full discrete state. W selects any physical output or coordinate. -/
def heldRow (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (W : Matrix Unit (ι ⊕ Unit) ℂ) (S : Matrix (ι ⊕ Unit) κ ℂ)
    (H : ℝ) (i : κ) (θ : ℝ) : ℂ :=
  let G := Matrix.fromBlocks A B (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ)
  (W * NormedSpace.exp ℂ (((θ*H:ℝ):ℂ) • G) * S) () i

omit [Fintype κ] [DecidableEq κ] in
theorem heldRow_continuous (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (W : Matrix Unit (ι ⊕ Unit) ℂ) (S : Matrix (ι ⊕ Unit) κ ℂ)
    (H : ℝ) (i : κ) : Continuous (heldRow A B W S H i) := by
  let G := Matrix.fromBlocks A B (0 : Matrix Unit ι ℂ) (0 : Matrix Unit Unit ℂ)
  letI : SeminormedRing (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) := Matrix.linftyOpNormedAlgebra
  have hc : Continuous (fun θ : ℝ => NormedSpace.exp ℂ (((θ*H:ℝ):ℂ) • G)) :=
    (NormedSpace.exp_continuous (𝕂:=ℂ)).comp (by fun_prop)
  unfold heldRow
  change Continuous (fun θ : ℝ => ((W * NormedSpace.exp ℂ (((θ*H:ℝ):ℂ) • G) * S) () i))
  simp only [Matrix.mul_apply]
  apply continuous_finset_sum
  intro j hj
  apply Continuous.mul _ continuous_const
  apply continuous_finset_sum
  intro k hk
  exact continuous_const.mul (hc.matrix_elem k j)

/-- Includes the continuous trace, in particular the delayed sample and each point
in the transport window, for an arbitrary bounded initial history. -/
theorem continuous_held_window (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (W : Matrix Unit (ι ⊕ Unit) ℂ) (S : Matrix (ι ⊕ Unit) κ ℂ)
    (F : Matrix κ κ ℂ) (hF : Article15.SchurStable F.charpoly)
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (x : κ → ℂ) (D : ℝ) (v : ℝ → ℂ),
      0 ≤ D → (∀ s, -τ ≤ s → s < 0 → ‖v s‖ ≤ D) →
      (∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
        v (((k : ℝ)+θ)*H) = ∑ i, heldRow A B W S H i θ * ((F^k).mulVec x) i) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖v (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖x‖ D :=
  Transport.schur_transport_stability F hF hH hτ _ (fun i => (heldRow_continuous A B W S H i).continuousOn)

end Joint.CascadeTransport
end
end CombinedSource48

/-! Source module Joint.CascadeTracking -/
section CombinedSource49

/-! Forced trajectories for the shared summing junction. The retained delay cells
hold old measured outputs, and the reference is added to the received output. -/
noncomputable section
namespace Joint.CascadeTracking
open Matrix Article15 Joint.Common Filter
open scoped Matrix Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed forcing on the complete frame state, with the direct algebraic
loop solved in the case where there is no delay cell. -/
def forcing (B : Matrix ι Unit ℂ) (D : Matrix Unit Unit ℂ) (r : ℂ) :
    (d : ℕ) → StateIndex ι d → ℂ
  | 0 => B *ᵥ (fun _ => (1-D () ())⁻¹*r)
  | n+1 => Sum.elim (B *ᵥ fun _ => r) (delayInput n *ᵥ fun _ => D () ()*r)

/-- The current undelayed sample, including the plant's phase feedthrough. -/
def output (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (r : ℂ) :
    (d : ℕ) → (StateIndex ι d → ℂ) → ℂ
  | 0, x => (1-D () ())⁻¹ * (r+(C *ᵥ x) ()) - r
  | n+1, x => (C *ᵥ (x ∘ Sum.inl)) () + D () ()*(r+x (Sum.inr (Fin.last n)))

/-- The equilibrium open state for constant source 2r and all stored outputs r. -/
def equilibrium (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (r : ℂ) (d : ℕ) :
    StateIndex ι d → ℂ :=
  let X : ι → ℂ := (2*r) • ((1-A)⁻¹ *ᵥ (fun i => B i ()))
  match d with
  | 0 => X
  | _+1 => Sum.elim X (fun _ => r)

private theorem open_equilibrium (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    (hDC : (phaseNumerator A B C D).eval 1 / A.charpoly.eval 1 = 1/2) (r : ℂ) :
    let x := (2*r) • ((1-A)⁻¹ *ᵥ (fun i => B i ()))
    A *ᵥ x + B *ᵥ (fun _ => 2*r) = x ∧ (C *ᵥ x) () + D () ()*(2*r) = r := by
  let b := fun i => B i ()
  let v := (1-A)⁻¹ *ᵥ b
  have hn : A.charpoly.eval 1 ≠ 0 := by intro e; simpa using hp 1 e
  have hu : IsUnit (1-A).det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [charpoly_eval] using hn
  have hv : (1-A) *ᵥ v = b := by
    rw [show v = (1-A)⁻¹ *ᵥ b from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rw [sub_mulVec,one_mulVec] at hv
  have hgain := (matrixTransfer_eq_phase_ratio A B C D 1 hn).trans hDC
  change (C () ⬝ᵥ ((1:ℂ) • 1 - A)⁻¹ *ᵥ b) + D () () = _ at hgain
  rw [one_smul] at hgain
  have hg : (C *ᵥ v) () + D () () = 1/2 := hgain
  change A *ᵥ ((2*r) • v) + B *ᵥ (fun _ => 2*r) = (2*r) • v ∧
    (C *ᵥ ((2*r) • v)) () + D () () * (2*r) = r
  rw [mulVec_smul,mulVec_smul]
  constructor
  · ext i
    have hi := congrFun hv i
    change v i-(A *ᵥ v) i = b i at hi
    simp [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, b] at hi ⊢
    linear_combination -(2*r)*hi
  · simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination (2*r)*hg

omit [DecidableEq ι] in
private theorem retained_fixed (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (r : ℂ) (n : ℕ) (x : ι → ℂ)
    (hx : A *ᵥ x + B *ᵥ (fun _ => 2*r) = x)
    (hy : (C *ᵥ x) () + D () ()*(2*r) = r) :
    retainedClosure A B C D n *ᵥ (Sum.elim x (fun _ => r)) + (show (ι ⊕ Fin (n+1) → ℂ) from forcing B D r (n+1)) =
      Sum.elim x (fun _ => r) := by
  rw [retainedClosure,fromBlocks_mulVec]
  have hxcomp : Sum.elim x (fun _ : Fin (n+1) => r) ∘ Sum.inl = x := rfl
  have hrcomp : Sum.elim x (fun _ : Fin (n+1) => r) ∘ Sum.inr = (fun _ => r) := rfl
  rw [hxcomp,hrcomp, ← mulVec_mulVec, Matrix.add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hlast : delayOutput n *ᵥ (fun _ => r) = fun _ => r := by
    ext j; simp [delayOutput, Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [hlast]
  ext i
  cases i with
  | inl i =>
    have hi := congrFun hx i
    change (A *ᵥ x) i + (B *ᵥ (fun _ => r)) i + (B *ᵥ (fun _ => r)) i = x i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique] at hi ⊢
    linear_combination hi
  | inr i =>
    change ((delayInput n *ᵥ (C *ᵥ x)) i +
      ((delayShift (n+1) *ᵥ (fun _ => r)) i +
      (delayInput n *ᵥ (D *ᵥ (fun _ => r))) i)) +
      (delayInput n *ᵥ (fun _ => D () ()*r)) i = r
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [delayShift_mulVec_zero]
      simp [delayInput,Matrix.mulVec,dotProduct] at hy ⊢
      linear_combination hy
    · rw [delayShift_mulVec_succ]
      simp [delayInput,Matrix.mulVec,dotProduct,Fin.succ_ne_zero]

/-- The open resolvent at DC gives a genuine equilibrium of the complete forced
state equations for every stack length. Its measured output equals r. -/
theorem equilibrium_is_fixed (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    (hd : 1-D () () ≠ 0)
    (hDC : (phaseNumerator A B C D).eval 1 / A.charpoly.eval 1 = 1/2) (r : ℂ) (d : ℕ) :
    let x := equilibrium A B r d
    phaseClosure A B C D d *ᵥ x + forcing B D r d = x ∧ output C D r d x = r := by
  let x := (2*r) • ((1-A)⁻¹ *ᵥ (fun i => B i ()))
  obtain ⟨hx,hy⟩ := open_equilibrium A B C D hp hDC r
  change A *ᵥ x + B *ᵥ (fun _ => 2*r) = x at hx
  change (C *ᵥ x) () + D () () * (2*r) = r at hy
  cases d with
  | zero =>
    have hu : (1-D () ())⁻¹*(r+(C *ᵥ x) ()) = 2*r := by
      field_simp [hd]
      linear_combination hy
    constructor
    · change staticClosure A B C D *ᵥ x + B *ᵥ (fun _ => (1-D () ())⁻¹*r) = x
      rw [staticClosure_mulVec, add_assoc, ← Matrix.mulVec_add]
      have hv : (1-D () ())⁻¹ • (C *ᵥ x) + (fun _ : Unit => (1-D () ())⁻¹*r) =
          fun _ => 2*r := by
        ext j; cases j
        change (1-D () ())⁻¹*((C *ᵥ x) ())+ (1-D () ())⁻¹*r = 2*r
        linear_combination hu
      rwa [hv]
    · change (1-D () ())⁻¹*(r+(C *ᵥ x) ())-r=r
      rw [hu]; ring
  | succ n =>
    refine ⟨retained_fixed A B C D r n x hx hy,?_⟩
    change (C *ᵥ x) () + D () ()*(r+r) = r
    simpa [two_mul] using hy

/-- The state recurrence with a constant reference and arbitrary initial
controller, plant and transport registers. -/
def trajectory {κ : Type*} [Fintype κ] (R : Matrix κ κ ℂ) (u x₀ : κ → ℂ) :
    ℕ → κ → ℂ
  | 0 => x₀
  | k+1 => R *ᵥ trajectory R u x₀ k + u

theorem trajectory_deviation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Matrix κ κ ℂ) (u x₀ e : κ → ℂ) (he : R *ᵥ e + u = e) (k : ℕ) :
    trajectory R u x₀ k - e = (R^k) *ᵥ (x₀-e) := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    rw [trajectory,pow_succ',←mulVec_mulVec,←ih,mulVec_sub]
    conv_lhs => rhs; rw [← he]
    abel

private def row (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) :
    (d : ℕ) → StateIndex ι d → ℂ
  | 0 => (1-D () ())⁻¹ • C ()
  | n+1 => Sum.elim (C ()) (Pi.single (Fin.last n) (D () ()))

omit [DecidableEq ι] in
private theorem output_difference (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (r : ℂ) (d : ℕ) (x e : StateIndex ι d → ℂ) :
    output C D r d x-output C D r d e = row C D d ⬝ᵥ (x-e) := by
  cases d with
  | zero =>
    change (1-D () ())⁻¹*(r+(C *ᵥ x) ())-r-((1-D () ())⁻¹*(r+(C *ᵥ e) ())-r) =
      ((1-D () ())⁻¹ • C ()) ⬝ᵥ (x-e)
    rw [smul_dotProduct,dotProduct_sub]
    change _ = (1-D () ())⁻¹*((C *ᵥ x) ()-(C *ᵥ e) ())
    ring
  | succ n =>
    change (C *ᵥ (x ∘ Sum.inl)) () + D () ()*(r+x (Sum.inr (Fin.last n))) -
        ((C *ᵥ (e ∘ Sum.inl)) () + D () ()*(r+e (Sum.inr (Fin.last n)))) =
        (Sum.elim (C ()) (Pi.single (Fin.last n) (D () ()))) ⬝ᵥ (x-e)
    simp only [dotProduct, Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,
      Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [Matrix.mulVec,dotProduct, Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
    ring

/-- Tracking in the forced loop, for every whole register length, including
the solved zero-delay static interconnection. Rates and prefactors can
depend on the chosen length, and work for every initial condition and command. -/
theorem all_delay_tracking (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (hDC : (phaseNumerator A B C D).eval 1 / A.charpoly.eval 1 = 1/2) (d : ℕ) :
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ (r : ℂ) (x₀ : StateIndex ι d → ℂ),
      let X := trajectory (phaseClosure A B C D d) (forcing B D r d) x₀
      let e := equilibrium A B r d
      (∀ k i, ‖X k i-e i‖ ≤ M*q^k*‖x₀-e‖) ∧
      (∀ k, ‖output C D r d (X k)-r‖ ≤ M*q^k*‖x₀-e‖) ∧
      Tendsto (fun k => output C D r d (X k)) atTop (𝓝 r) := by
  have hn := feedthrough_norm_lt_one A B C D hp hμ hb
  have hd : 1-D () () ≠ 0 := by intro e; rw [← sub_eq_zero.mp e] at hn; simp at hn
  obtain ⟨K,q,hK,hq,hql,hpow⟩ := phaseClosure_exponentiallyStable A B C D hp hμ hb d
  let L : ℝ := ∑ i, ‖row C D d i‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := (1+L)*K
  have hKM : K ≤ M := by dsimp [M]; nlinarith
  have hLM : L*K ≤ M := by dsimp [M]; nlinarith
  refine ⟨M,q,by dsimp [M]; positivity,hq,hql,?_⟩
  intro r x₀
  let e := equilibrium A B r d
  let X := trajectory (phaseClosure A B C D d) (forcing B D r d) x₀
  obtain ⟨he,hy⟩ := equilibrium_is_fixed A B C D hp hd hDC r d
  have hdev (k : ℕ) := trajectory_deviation (phaseClosure A B C D d) (forcing B D r d) x₀ e he k
  have hs (k : ℕ) (i : StateIndex ι d) : ‖X k i-e i‖ ≤ K*q^k*‖x₀-e‖ := by
    change ‖(X k-e) i‖ ≤ _
    rw [hdev]
    exact hpow _ _ _
  have hout (k : ℕ) : ‖output C D r d (X k)-r‖ ≤ M*q^k*‖x₀-e‖ := by
    rw [show output C D r d (X k)-r = row C D d ⬝ᵥ (X k-e) by
      conv_lhs => rhs; rw [← hy]
      exact output_difference C D r d _ _]
    calc
      _ ≤ ∑ i, ‖row C D d i * (X k-e) i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖row C D d i‖ * (K*q^k*‖x₀-e‖) := by
        apply Finset.sum_le_sum
        intro i _; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs k i) (norm_nonneg _)
      _ = (L*K)*q^k*‖x₀-e‖ := by rw [← Finset.sum_mul]; dsimp [L]; ring
      _ ≤ _ := by gcongr
  refine ⟨fun k i => (hs k i).trans (by gcongr),hout,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) hout
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hql).const_mul M).mul_const ‖x₀-e‖

/-- Observation at another hold phase of the same command and the same open
state. Only the measurement phase C,D participates in the feedback. -/
def phaseObservation (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (Q : Matrix Unit ι ℂ) (v r : ℂ) : (d : ℕ) → (StateIndex ι d → ℂ) → ℂ
  | 0, x => (Q *ᵥ x) () + v*((1-D () ())⁻¹*(r+(C *ᵥ x) ()))
  | n+1, x => (Q *ᵥ (x ∘ Sum.inl)) () + v*(r+x (Sum.inr (Fin.last n)))

private def phaseErrorRow (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (Q : Matrix Unit ι ℂ) (v : ℂ) : (d : ℕ) → StateIndex ι d → ℂ
  | 0 => Q () + (v*(1-D () ())⁻¹) • C ()
  | n+1 => Sum.elim (Q ()) (Pi.single (Fin.last n) v)

omit [DecidableEq ι] in
private theorem phase_difference (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (Q : Matrix Unit ι ℂ) (v r : ℂ) (d : ℕ) (x e : StateIndex ι d → ℂ) :
    phaseObservation C D Q v r d x-phaseObservation C D Q v r d e =
      phaseErrorRow C D Q v d ⬝ᵥ (x-e) := by
  cases d with
  | zero =>
    change (Q *ᵥ x) () + v*((1-D () ())⁻¹*(r+(C *ᵥ x) ())) -
       ((Q *ᵥ e) () + v*((1-D () ())⁻¹*(r+(C *ᵥ e) ()))) =
       (Q () + (v*(1-D () ())⁻¹) • C ()) ⬝ᵥ (x-e)
    rw [add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub]
    change _ = (Q *ᵥ x) ()-(Q *ᵥ e) ()+v*(1-D () ())⁻¹*((C *ᵥ x) ()-(C *ᵥ e) ())
    ring
  | succ n =>
    change (Q *ᵥ (x ∘ Sum.inl)) () + v*(r+x (Sum.inr (Fin.last n))) -
        ((Q *ᵥ (e ∘ Sum.inl)) () + v*(r+e (Sum.inr (Fin.last n)))) =
        (Sum.elim (Q ()) (Pi.single (Fin.last n) v)) ⬝ᵥ (x-e)
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,
      Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [Matrix.mulVec,dotProduct,Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
    ring

private theorem phase_equilibrium (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C Q : Matrix Unit ι ℂ) (D V : Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    (hd : 1-D () () ≠ 0)
    (hDC : (phaseNumerator A B C D).eval 1 / A.charpoly.eval 1 = 1/2)
    (hQ : (phaseNumerator A B Q V).eval 1 / A.charpoly.eval 1 = 1/2) (r : ℂ) (d : ℕ) :
    phaseObservation C D Q (V () ()) r d (equilibrium A B r d) = r := by
  let x := (2*r) • ((1-A)⁻¹ *ᵥ (fun i => B i ()))
  have hy := (open_equilibrium A B C D hp hDC r).2
  have hv := (open_equilibrium A B Q V hp hQ r).2
  change (Q *ᵥ x) () + V () ()*(2*r) = r at hv
  change (C *ᵥ x) () + D () ()*(2*r) = r at hy
  cases d with
  | zero =>
    have hu : (1-D () ())⁻¹*(r+(C *ᵥ x) ()) = 2*r := by
      field_simp [hd]; linear_combination hy
    change (Q *ᵥ x) () + V () ()*((1-D () ())⁻¹*(r+(C *ᵥ x) ())) = r
    rwa [hu]
  | succ n =>
    change (Q *ᵥ x) () + V () ()*(r+r) = r
    simpa [two_mul] using hv

/-- Exponential tracking of the continuous physical trace and its whole
transport history. The supplied phase family reconstructs the physical output
from the same open states and the held source, with its measurable DC value
at each phase. Any bounded prehistory and every initial sampled state are allowed. -/
theorem continuous_phase_tracking (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hp : SchurStable A.charpoly)
    {μ : ℝ} (hμ : μ < 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖(phaseNumerator A B C D).eval z / A.charpoly.eval z‖ ≤ μ)
    (hDC : (phaseNumerator A B C D).eval 1 / A.charpoly.eval 1 = 1/2)
    (Q : ℝ → Matrix Unit ι ℂ) (V : ℝ → Matrix Unit Unit ℂ)
    (hQc : ∀ i, ContinuousOn (fun θ => Q θ () i) (Set.Icc 0 1))
    (hVc : ContinuousOn (fun θ => V θ () ()) (Set.Icc 0 1))
    (hQ : ∀ θ ∈ Set.Icc (0:ℝ) 1, (phaseNumerator A B (Q θ) (V θ)).eval 1 /
      A.charpoly.eval 1 = 1/2) (d : ℕ) {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (r : ℂ) (x₀ : StateIndex ι d → ℂ) (L : ℝ) (y : ℝ → ℂ),
      0 ≤ L → (∀ s, -τ ≤ s → s < 0 → ‖y s-r‖ ≤ L) →
      (∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
        y (((k:ℝ)+θ)*H) = phaseObservation C D (Q θ) (V θ () ()) r d
          (trajectory (phaseClosure A B C D d) (forcing B D r d) x₀ k)) →
      ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖y (t-u)-r‖ ≤ M*Real.exp (-a*t)*max ‖x₀-equilibrium A B r d‖ L := by
  let rowₚ := fun (i : StateIndex ι d) (θ : ℝ) => phaseErrorRow C D (Q θ) (V θ () ()) d i
  have hrow : ∀ i, ContinuousOn (rowₚ i) (Set.Icc 0 1) := by
    intro i
    cases d with
    | zero => exact (hQc i).add ((hVc.mul continuousOn_const).mul continuousOn_const)
    | succ n =>
      cases i with
      | inl j => exact hQc j
      | inr j =>
        change ContinuousOn (fun θ => (Pi.single (Fin.last n) (V θ () ()) : Fin (n+1) → ℂ) j) _
        by_cases hj : j = Fin.last n
        · subst j; simpa using hVc
        · simpa [Pi.single_eq_of_ne hj] using
            (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Set.Icc 0 1))
  have hs := phaseClosure_schur A B C D hp hμ hb d
  obtain ⟨M,a,hM,ha,hout⟩ := Joint.Transport.schur_transport_stability _ hs hH hτ rowₚ hrow
  refine ⟨M,a,hM,ha,?_⟩
  intro r x₀ L y hL hhist hframe
  have hn := feedthrough_norm_lt_one A B C D hp hμ hb
  have hd : 1-D () () ≠ 0 := by intro e; rw [← sub_eq_zero.mp e] at hn; simp at hn
  let e := equilibrium A B r d
  have he := (equilibrium_is_fixed A B C D hp hd hDC r d).1
  apply hout (x₀-e) L (fun t => y t-r) hL hhist
  intro k θ hθ hθ'
  rw [hframe k θ hθ hθ']
  have hv := phase_equilibrium A B C (Q θ) D (V θ) hp hd hDC (hQ θ ⟨hθ,hθ'.le⟩) r d
  conv_lhs => rhs; rw [← hv]
  rw [phase_difference, trajectory_deviation _ _ _ _ he]
  rfl

end Joint.CascadeTracking
end
end CombinedSource49

/-! Source module Joint.CascadeDesignTracking -/
section CombinedSource50

/-! Forced tracking in the literal four-register predictor with arbitrary Hurwitz
physical plant. At nonnegative real time the output is reconstructed directly
from the exact hold phase. Negative-time output comes from the supplied history. -/
noncomputable section
namespace Joint.CascadeDesignTracking
open Matrix Set MeasureTheory Article15 Joint.CascadeDesign Joint.CascadeTracking
open scoped Matrix Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuous_flow (A : Matrix ι ι ℝ) : Continuous (CascadeZOH.flow A) := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private theorem phase_direct_cont (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H : ℝ) :
    Continuous (CascadeZOH.phaseDirect A B C H) := by
  have hg : Continuous (CascadeZOH.impulse A B C) :=
    continuous_const.matrix_dotProduct ((continuous_flow A).matrix_mulVec continuous_const)
  exact (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable _ _) 0).comp
    (continuous_id.mul continuous_const)

private theorem output_rows_cont (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H K t : ℝ) :
    (∀ i, Continuous (fun θ => openRow A B C H θ K t () i)) ∧
    Continuous (fun θ => openDirect A B C H θ K t () ()) := by
  have hc : Continuous (fun θ => (CascadeZOH.phaseDirect A B C H θ : ℂ)) :=
    Complex.continuous_ofReal.comp (phase_direct_cont A B C H)
  constructor
  · intro i
    cases i with
    | inl j => exact (continuous_const.mul hc).mul continuous_const
    | inr j =>
      apply Complex.continuous_ofReal.comp
      have hh := (continuous_flow A).comp (continuous_id.mul (continuous_const (y := H)))
      change Continuous (fun θ : ℝ => ∑ i, C i * (CascadeZOH.flow A (θ*H)) i j)
      exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hh.matrix_elem i j))
  · exact (continuous_const.mul hc).mul continuous_const

/-- At time s≥0 the trace uses k=floor(s/H), θ=s/H−k and the actual forced
four-register/plant state. At earlier times it uses the given output history. -/
def physicalTrace (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H φ K t : ℝ) (d : ℕ)
    (r : ℂ) (x₀ : Joint.Common.StateIndex (Fin 4 ⊕ ι) d → ℂ) (hist : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s < 0 then hist s else
    let k := ⌊s/H⌋₊
    let θ := s/H-(k:ℝ)
    let X := trajectory (closed A B C H φ K t d)
      (forcing (openInput A B H K t) (openDirect A B C H φ K t) r d) x₀ k
    phaseObservation (openRow A B C H φ K t) (openDirect A B C H φ K t)
      (openRow A B C H θ K t) (openDirect A B C H θ K t () ()) r d X

private theorem trace_frame (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H : ℝ} (hH : 0 < H)
    (φ K t : ℝ) (d : ℕ) (r : ℂ) (x₀ : Joint.Common.StateIndex (Fin 4 ⊕ ι) d → ℂ)
    (hist : ℝ → ℂ) (k : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    physicalTrace A B C H φ K t d r x₀ hist (((k:ℝ)+θ)*H) =
      phaseObservation (openRow A B C H φ K t) (openDirect A B C H φ K t)
        (openRow A B C H θ K t) (openDirect A B C H θ K t () ()) r d
        (trajectory (closed A B C H φ K t d)
          (forcing (openInput A B H K t) (openDirect A B C H φ K t) r d) x₀ k) := by
  have hf : ⌊(k:ℝ)+θ⌋₊ = k := by rw [add_comm, Nat.floor_add_natCast h0,Nat.floor_eq_zero.mpr h1,zero_add]
  simp [physicalTrace,not_lt.mpr (mul_nonneg (add_nonneg k.cast_nonneg h0) hH.le),
    mul_div_cancel_right₀ _ hH.ne',hf]

/-- Every state component and the continuous output over the entire transport
window converge exponentially from arbitrary initial conditions. -/
def ReferenceTracking (A : Matrix ι ι ℝ) (B C : ι → ℝ) (H τ K t : ℝ) : Prop :=
  let φ := Joint.Transport.phase H τ
  let d := Joint.Transport.frameLag H τ
  let M := openState A B H K t
  let b := openInput A B H K t
  let v := openDirect A B C H φ K t
  (∃ G q : ℝ, 0 < G ∧ 0 < q ∧ q < 1 ∧ ∀ (r : ℂ)
    (x₀ : Joint.Common.StateIndex (Fin 4 ⊕ ι) d → ℂ) (k : ℕ) i,
    ‖trajectory (closed A B C H φ K t d) (forcing b v r d) x₀ k i - equilibrium M b r d i‖ ≤
      G*q^k*‖x₀-equilibrium M b r d‖) ∧
  ∃ G a : ℝ, 0 < G ∧ 0 < a ∧ ∀ (r : ℂ) (x₀ : Joint.Common.StateIndex (Fin 4 ⊕ ι) d → ℂ)
    (hist : ℝ → ℂ) (L : ℝ), 0 ≤ L → (∀ s, -τ ≤ s → s < 0 → ‖hist s-r‖ ≤ L) →
    ∀ s u : ℝ, 0 ≤ s → 0 ≤ u → u ≤ τ →
      ‖physicalTrace A B C H φ K t d r x₀ hist (s-u)-r‖ ≤
        G*Real.exp (-a*s)*max ‖x₀-equilibrium M b r d‖ L

theorem tracking_of_physical_gain (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H τ K t : ℝ}
    (hH : 0 < H) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hF : SchurStable (Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)).charpoly)
    (hg : IntegrableOn (CascadeZOH.impulse A B C) (Ici 0))
    (hK : (∫ s in Ici 0, CascadeZOH.impulse A B C s) = K) (hn : K ≠ 0)
    (hb : ∀ x : ℂ, ‖x‖ = 1 → ‖CascadeFeedback.loop
      (CascadeHeld.coeff (CascadeZOH.impulse A B C) H (Joint.Transport.phase H τ)) K t x‖ ≤ 1/2) :
    ReferenceTracking A B C H τ K t := by
  let φ := Joint.Transport.phase H τ
  let d := Joint.Transport.frameLag H τ
  let M := openState A B H K t
  let b := openInput A B H K t
  let c := openRow A B C H φ K t
  let v := openDirect A B C H φ K t
  have hφ := (Joint.Transport.phase_mem hH hτ).1
  have hm := open_schur A B H K ht hF
  have eqDC := dc_open_ratio A B C hH hφ ht hF hg hK hn
  have hbound (z : ℂ) (hz : ‖z‖=1) :
      ‖(phaseNumerator M b c v).eval z / M.charpoly.eval z‖ ≤ (1/2:ℝ) := by
    rw [open_ratio A B C hH hφ ht hF hz]
    exact hb z⁻¹ (by simp [hz])
  obtain ⟨G,q,hG,hq,hql,hh⟩ := all_delay_tracking M b c v hm
    (show (1/2:ℝ)<1 by norm_num) hbound eqDC d
  constructor
  · exact ⟨G,q,hG,hq,hql,fun r x k i => (hh r x).1 k i⟩
  have hc := output_rows_cont A B C H K t
  obtain ⟨G,a,hG,ha,hh⟩ := continuous_phase_tracking M b c v hm
    (show (1/2:ℝ)<1 by norm_num) hbound eqDC
    (fun θ => openRow A B C H θ K t) (fun θ => openDirect A B C H θ K t)
    (fun i => (hc.1 i).continuousOn) hc.2.continuousOn
    (fun θ hθ => dc_open_ratio A B C hH hθ.1 ht hF hg hK hn) d hH hτ
  refine ⟨G,a,hG,ha,?_⟩
  intro r x₀ hist L hL hhist
  apply hh r x₀ L (physicalTrace A B C H φ K t d r x₀ hist) hL
  · intro s hs hs'; simpa [physicalTrace,hs'] using hhist s hs hs'
  · exact trace_frame A B C hH φ K t d r x₀ hist

/-- Signed stable physical plants, with the prescribed moment-based tuning. -/
theorem signed_all_delay_tracking (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H τ : ℝ} (hH : 0 < H)
    (hτ : 0 ≤ τ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hK : (∫ s in Ici 0, CascadeZOH.impulse A B C s) ≠ 0) :
    let g := CascadeZOH.impulse A B C
    let K := ∫ s in Ici 0, g s
    let t := 16 * Real.sqrt ((∫ s in Ici 0, |g s|) * (∫ s in Ici 0, (1+s/H)^2*|g s|)/K^2)
    ReferenceTracking A B C H τ K t := by
  dsimp only
  obtain ⟨hs,hg,hm⟩ := CascadeZOH.hurwitz_physical_data A B C hH hA
  have hphase := (Joint.Transport.phase_mem hH hτ).1
  obtain ⟨hb,_⟩ := CascadeFeedback.continuous_signed_synthesis hH hphase _ hg hm hK
  exact tracking_of_physical_gain A B C hH hτ (by positivity) hs hg rfl hK hb

/-- Nonnegative-impulse realizations use the single common setting a=1/5. -/
theorem positive_all_delay_tracking (A : Matrix ι ι ℝ) (B C : ι → ℝ) {H τ : ℝ} (hH : 0 < H)
    (hτ : 0 ≤ τ) (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0)
    (hpos : ∀ s ∈ Ici 0, 0 ≤ CascadeZOH.impulse A B C s) (hK : 0 < ∫ s in Ici 0, CascadeZOH.impulse A B C s) :
    ReferenceTracking A B C H τ (∫ s in Ici 0, CascadeZOH.impulse A B C s) 0 := by
  obtain ⟨hs,hg,_⟩ := CascadeZOH.hurwitz_physical_data A B C hH hA
  have hphase := (Joint.Transport.phase_mem hH hτ).1
  obtain ⟨hb,_⟩ := CascadeFeedback.continuous_positive_synthesis hH hphase _ hg hpos hK
  exact tracking_of_physical_gain A B C hH hτ le_rfl hs hg rfl hK.ne' hb

end Joint.CascadeDesignTracking
end
end CombinedSource50

/-! Source module Joint.CascadeLyapunov -/
section CombinedSource51

/-! From the Lyapunov equation to a computable impulse envelope.
The two quadratic inequalities permit exact spectral constants or conservative bounds. -/
noncomputable section
namespace Joint.CascadeLyapunov
open Set Matrix
open scoped BigOperators Matrix MatrixOrder

/-- Scalar storage comparison with the exact decay rate, on the positive half-line. -/
theorem storage_decay (E dE : ℝ → ℝ) (η : ℝ)
    (hd : ∀ s, 0 ≤ s → HasDerivAt E (dE s) s)
    (hineq : ∀ s, 0 ≤ s → dE s ≤ -(2*η)*E s) (s : ℝ) (hs : 0 ≤ s) :
    E s ≤ E 0 * (Real.exp (-(η*s)))^2 := by
  let F (t : ℝ) := E t * Real.exp ((2*η)*t)
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F
      ((dE t)*Real.exp ((2*η)*t)+ E t*(Real.exp ((2*η)*t)*(2*η))) t := by
    simpa [F] using (hd t ht).mul (((hasDerivAt_id t).const_mul (2*η)).exp)
  have ha : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have hb := mul_le_mul_of_nonneg_right (hineq t (interior_subset ht))
      (Real.exp_pos ((2*η)*t)).le
    linarith only [hb]
  have h := ha (mem_Ici.mpr (le_refl 0)) hs hs
  simp [F] at h
  have hr : Real.exp ((2*η)*s) * (Real.exp (-(η*s)))^2 = 1 := by
    rw [sq,← mul_assoc,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1; congr 1; ring
  calc
    E s = (E s*Real.exp (2*η*s))*(Real.exp (-(η*s)))^2 := by rw [mul_assoc,hr,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (W : Matrix ι ι ℝ) (x : ι → ℝ) := dotProduct x (W.mulVec x)

/-- The derivative of the actual quadratic storage along an arbitrary state
solution x'=Ax, derived from the matrix Lyapunov equation. -/
theorem energy_derivative (A W : Matrix ι ι ℝ) (hw : A.transpose * W + W*A = -1)
    (x : ℝ → ι → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) ((A.mulVec (x t)) i) t) :
    HasDerivAt (fun s => energy W (x s)) (-(dotProduct (x t) (x t))) t := by
  let v := x t
  have hW (i : ι) : HasDerivAt (fun s => (W.mulVec (x s)) i) ((W.mulVec (A.mulVec v)) i) t := by
    simpa only [Matrix.mulVec,dotProduct] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) => (hx j).const_mul (W i j)))
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) => (hx i).mul (hW i))
  change HasDerivAt (fun s => ∑ i, x s i * (W.mulVec (x s)) i) _ t
  convert he using 1
  rw [Finset.sum_add_distrib]
  change -(v ⬝ᵥ v) = ((A *ᵥ v) ⬝ᵥ (W *ᵥ v)) + v ⬝ᵥ (W *ᵥ (A *ᵥ v))
  have hh := congrArg (fun M : Matrix ι ι ℝ => v ⬝ᵥ (M *ᵥ v)) hw
  simp only [add_mulVec,dotProduct_add,← mulVec_mulVec,neg_mulVec,one_mulVec,dotProduct_neg] at hh
  rw [dotProduct_mulVec v A.transpose,vecMul_transpose] at hh
  exact hh.symm

/-- If r bounds the largest eigenvalue of W in quadratic-form order and c bounds
the output in the W norm, the rate is exactly 1/(2r) and the prefactor is c b,
where b bounds the weighted norm of the impulse initial state. -/
theorem matrix_impulse_envelope (A W : Matrix ι ι ℝ) (hw : A.transpose*W+W*A = -1)
    (C : ι → ℝ) (x : ℝ → ι → ℝ) {r c b : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hW : ∀ v, energy W v ≤ r*dotProduct v v)
    (hC : ∀ v, (dotProduct C v)^2 ≤ c^2 * energy W v)
    (hB : energy W (x 0) ≤ b^2)
    (hx : ∀ s, 0 ≤ s → ∀ i, HasDerivAt (fun t => x t i) ((A.mulVec (x s)) i) s)
    (s : ℝ) (hs : 0 ≤ s) :
    |dotProduct C (x s)| ≤ (c*b)*Real.exp (-((1/(2*r))*s)) := by
  let η := 1/(2*r)
  have hη : 2*η=1/r := by dsimp [η]; field_simp
  have hd := storage_decay (fun t => energy W (x t)) (fun t => -(dotProduct (x t) (x t))) η
    (fun t ht => energy_derivative A W hw x t (hx t ht)) (fun t _ => by
      rw [hη]; have hh := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hW (x t))
      simpa only [div_eq_mul_inv,one_mul,mul_one,neg_mul,mul_comm] using neg_le_neg hh) s hs
  let e := Real.exp (-(η*s))
  have hle : energy W (x s) ≤ b^2*e^2 := hd.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  have hsq := (hC (x s)).trans (mul_le_mul_of_nonneg_left hle (sq_nonneg c))
  have he : 0 ≤ (c*b)*e := mul_nonneg (mul_nonneg hc hb) (Real.exp_pos _).le
  change |dotProduct C (x s)| ≤ (c*b)*e
  apply le_of_pow_le_pow_left₀ (n:=2) (by omega) he
  rw [sq_abs]; nlinarith only [hsq]

/-- Euclidean norm in the finite real coordinates used in the Lyapunov equation. -/
def euclid (v : ι → ℝ) := Real.sqrt (dotProduct v v)

omit [DecidableEq ι] in
private theorem euclid_sq (v : ι → ℝ) : (euclid v)^2=dotProduct v v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

private theorem eigen_energy_bound (W : Matrix ι ι ℝ) (hw : W.IsHermitian) (r : ℝ)
    (hr : ∀ i, hw.eigenvalues i ≤ r) (v : ι → ℝ) : energy W v ≤ r*(v ⬝ᵥ v) := by
  let U : Matrix ι ι ℝ := hw.eigenvectorUnitary
  let y := U.transpose.mulVec v
  have hU : U*U.transpose = 1 := by
    simpa only [U,← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] using
      unitary.coe_mul_star_self hw.eigenvectorUnitary
  have he : W = U*diagonal hw.eigenvalues*U.transpose := by
    simpa only [U, star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hw.spectral_theorem
  have hnorm : v ⬝ᵥ v = y ⬝ᵥ y := by
    dsimp only [y]; nth_rw 2 [← one_mulVec v]
    rw [← hU,← mulVec_mulVec,dotProduct_mulVec v U, ← mulVec_transpose]
  rw [energy,he,hnorm,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v U,← mulVec_transpose]
  change y ⬝ᵥ (diagonal hw.eigenvalues *ᵥ y) ≤ r*(y ⬝ᵥ y)
  simp only [dotProduct,mulVec_diagonal,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by nlinarith only [mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (y i))])

/-- The paper's own prefactor and decay rate, computed from the positive
Lyapunov matrix. Taking `r` equal to the largest eigenvalue is permitted. -/
theorem square_root_impulse_envelope (A W : Matrix ι ι ℝ) (hW : W.PosDef)
    (hw : A.transpose*W + W*A = -1) (C : ι → ℝ) (x : ℝ → ι → ℝ)
    {r : ℝ} (hr : 0 < r) (hmax : ∀ i, hW.1.eigenvalues i ≤ r)
    (hx : ∀ s, 0 ≤ s → ∀ i, HasDerivAt (fun t => x t i) ((A.mulVec (x s)) i) s)
    (s : ℝ) (hs : 0 ≤ s) :
    let R := CFC.sqrt W
    |dotProduct C (x s)| ≤ (euclid (C ᵥ* R⁻¹)*euclid (R *ᵥ (x 0)))*Real.exp (-((1/(2*r))*s)) := by
  let R := CFC.sqrt W
  have hRR : R*R=W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hu : IsUnit R := isUnit_mul_self_iff.mp (hRR.symm ▸ hW.isUnit)
  have hR : R.transpose = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact (CFC.sqrt_nonneg W).posSemidef.1
  have he (v : ι → ℝ) : energy W v = (R*ᵥ v) ⬝ᵥ (R*ᵥ v) := by
    rw [energy,← hRR,← mulVec_mulVec,dotProduct_mulVec, ← mulVec_transpose,hR]
  apply matrix_impulse_envelope A W hw C x hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (eigen_energy_bound W hW.1 r hmax) _ _ hx s hs
  · intro v
    change (C ⬝ᵥ v)^2 ≤ (euclid (C ᵥ* R⁻¹))^2*energy W v
    rw [euclid_sq,he]
    have hp : (C ᵥ* R⁻¹) ⬝ᵥ (R *ᵥ v) = C ⬝ᵥ v := by
      rw [dotProduct_mulVec,vecMul_vecMul,nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hu),vecMul_one]
    rw [← hp]
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (C ᵥ* R⁻¹) (R *ᵥ v)
  · change energy W (x 0) ≤ (euclid (R *ᵥ x 0))^2
    rw [he,euclid_sq]

/-- Exact Lyapunov prefactor and exponent for the physical impulse C exp(sA) B.
Every positive spectral upper bound r is valid, in particular the top eigenvalue. -/
theorem physical_exponential_envelope (A W : Matrix ι ι ℝ) (hW : W.PosDef)
    (hw : A.transpose*W + W*A = -1) (B C : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (hmax : ∀ i, hW.1.eigenvalues i ≤ r) (s : ℝ) (hs : 0 ≤ s) :
    let R := CFC.sqrt W
    |CascadeZOH.impulse A B C s| ≤ (euclid (C ᵥ* R⁻¹)*euclid (R *ᵥ B))*Real.exp (-((1/(2*r))*s)) := by
  let x (t : ℝ) := (CascadeZOH.flow A t).mulVec B
  have hx (t : ℝ) (i : ι) : HasDerivAt (fun u => x u i) ((A.mulVec (x t)) i) t := by
    have hd : HasDerivAt (CascadeZOH.flow A) (A * CascadeZOH.flow A t) t := by
      letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
      letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
      letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
      exact hasDerivAt_exp_smul_const' A t
    dsimp only [x]; rw [Matrix.mulVec_mulVec]
    exact HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j)).mul_const (B j))
  have he := square_root_impulse_envelope A W hW hw C x hr hmax (fun t _ => hx t) s hs
  have h0 : x 0 = B := by simp [x,CascadeZOH.flow,NormedSpace.exp_zero]
  dsimp only at he ⊢
  rw [h0] at he
  exact he

end Joint.CascadeLyapunov
end
end CombinedSource51

/-! Source module Joint.CascadeGramian -/
section CombinedSource52

/-! The continuous quadratic storage of a Hurwitz plant is constructed by integration. -/
noncomputable section
namespace Joint.CascadeGramian
open Set Filter Matrix MeasureTheory
open scoped BigOperators Topology Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev E (A : Matrix ι ι ℝ) (s : ℝ) := CascadeZOH.flow A s
private def R (A : Matrix ι ι ℝ) (s : ℝ) := (E A s).transpose * E A s

private def entryIntegral (F : ℝ → Matrix ι ι ℝ) : Matrix ι ι ℝ := fun i j => ∫ t in Ici 0, F t i j

def gramian (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := entryIntegral (R A)

private theorem hdflow (A : Matrix ι ι ℝ) (s : ℝ) (i j : ι) :
    HasDerivAt (fun t => E A t i j) ((E A s*A) i j) s := by
  have hd : HasDerivAt (CascadeZOH.flow A) (CascadeZOH.flow A s * A) s := by
    letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
    letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
    exact hasDerivAt_exp_smul_const A s
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j

private theorem hdR (A : Matrix ι ι ℝ) (i j : ι) (s : ℝ) :
    HasDerivAt (fun t => R A t i j) ((A.transpose * R A s + R A s * A) i j) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) =>
    (hdflow A s k i).mul (hdflow A s k j))
  convert h using 1
  rw [Finset.sum_add_distrib]
  change (A.transpose * ((E A s).transpose * E A s)) i j + (((E A s).transpose * E A s)*A) i j = _
  rw [← Matrix.mul_assoc A.transpose, ← Matrix.transpose_mul, Matrix.mul_assoc _ _ A]
  rfl

private theorem entryBound (A : Matrix ι ι ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    ∃ V η : ℝ, 0 < V ∧ 0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j, |E A t i j| ≤ V*Real.exp (-(η*t)) := by
  obtain ⟨V,η,hV,hη,hb⟩ := CascadeDecay.hurwitz_semigroup_bound (Complex.ofRealHom.mapMatrix A) hA
  refine ⟨V,η,hV,hη,?_⟩
  intro t ht i j
  have ht' := hb t ht
  rw [← CascadeDecay.complexified_flow] at ht'
  let M := Complex.ofRealHom.mapMatrix (E A t)
  have hf : ‖M i j‖₊ ≤ ∑ j, ‖M i j‖₊ := Finset.single_le_sum (f:=fun j => ‖M i j‖₊) (by intros; positivity) (Finset.mem_univ j)
  have hp := hf.trans (Finset.le_sup (f:=fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
  have hr : ‖M i j‖ ≤ Article15.matrixRowNorm M := hp
  have hh := hr.trans ht'
  change ‖((E A t i j : ℝ):ℂ)‖ ≤ _ at hh
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh

private theorem gramData (A : Matrix ι ι ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) (i j : ι) :
    IntegrableOn (fun s => R A s i j) (Ici 0) ∧ Tendsto (fun s => R A s i j) atTop (𝓝 0) := by
  obtain ⟨V,η,hV,hη,hb⟩ := entryBound A hA
  have h2 : 0 < 2*η := by positivity
  have hi : IntegrableOn (fun s : ℝ => V^2*Real.exp (-(2*η*s))) (Ici 0) := by
    simpa [CascadeDecay.kernel] using (CascadeDecay.kernel_integrable h2 0).const_mul (V^2)
  have lim : Tendsto (fun s : ℝ => V^2*Real.exp (-(2*η*s))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos h2).mpr tendsto_id))
    simpa using hl.const_mul (V^2)
  have hp (s : ℝ) (hs : 0 ≤ s) (k : ι) : ‖E A s k i * E A s k j‖ ≤ V^2*Real.exp (-(2*η*s)) := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ (V*Real.exp (-(η*s))) * (V*Real.exp (-(η*s))) :=
        mul_le_mul (hb s hs k i) (hb s hs k j) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show -(2*η*s) = -(η*s) + -(η*s) by ring,Real.exp_add]; ring
  constructor
  · apply integrable_finset_sum
    intro k _
    have hc (j : ι) : Continuous (fun t => E A t k j) := continuous_iff_continuousAt.mpr fun t => (hdflow A t k j).continuousAt
    exact hi.mono' ((hc i).mul (hc j)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun s hs => hp s hs k)))
  · convert tendsto_finset_sum Finset.univ (fun k _ => squeeze_zero_norm' (a:=fun s : ℝ => V^2*Real.exp (-(2*η*s)))
      ((eventually_ge_atTop (0:ℝ)).mono (fun s hs => hp s hs k)) lim) using 1; simp [R,Matrix.mul_apply]

omit [DecidableEq ι] in
private theorem integral_left_mul (F : ℝ → Matrix ι ι ℝ) (hF : ∀ i j, IntegrableOn (fun s => F s i j) (Ici 0))
    (M : Matrix ι ι ℝ) (i j : ι) :
    (M * (entryIntegral F)) i j = ∫ s in Ici 0, (M * F s) i j := by
  simp only [entryIntegral,Matrix.mul_apply,integral_finset_sum Finset.univ (fun k _ => (hF k j).const_mul (M i k)),integral_const_mul]

omit [DecidableEq ι] in
private theorem integral_right_mul (F : ℝ → Matrix ι ι ℝ) (hF : ∀ i j, IntegrableOn (fun s => F s i j) (Ici 0))
    (M : Matrix ι ι ℝ) (i j : ι) :
    ((entryIntegral F) * M) i j = ∫ s in Ici 0, (F s * M) i j := by
  simp only [entryIntegral,Matrix.mul_apply,integral_finset_sum Finset.univ (fun k _ => (hF i k).mul_const (M k j)),integral_mul_const]

/-- The time-domain observability Gramian solves the exact Lyapunov equation. -/
theorem gramian_equation (A : Matrix ι ι ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    A.transpose * gramian A + gramian A * A = -1 := by
  ext i j
  have hf := fun k l => (gramData A hA k l).1
  have hl : IntegrableOn (fun t => (A.transpose * R A t) i j) (Ici 0) :=
    integrable_finset_sum _ (fun k _ => (hf k j).const_mul (A.transpose i k))
  have hr : IntegrableOn (fun t => (R A t * A) i j) (Ici 0) :=
    integrable_finset_sum _ (fun k _ => (hf i k).mul_const (A k j))
  have hs := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hdR A i j s)
    (IntegrableOn.mono_set (hl.add hr) Ioi_subset_Ici_self) (gramData A hA i j).2
  change (A.transpose * (entryIntegral (R A))) i j +
      ((entryIntegral (R A))*A) i j = _
  rw [integral_left_mul (R A) hf,integral_right_mul (R A) hf,← integral_add hl hr,integral_Ici_eq_integral_Ioi]
  simpa [R,CascadeZOH.flow,NormedSpace.exp_zero] using hs

/-- The constructed Gramian is strictly positive on every nonzero vector. -/
theorem gramian_posDef (A : Matrix ι ι ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    (gramian A).PosDef := by
  have hf := fun k l => (gramData A hA k l).1
  constructor
  · change (gramian A).conjTranspose = gramian A
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    apply integral_congr_ae
    filter_upwards with t
    exact congrFun (congrFun (show (R A t).transpose = R A t by simp [R,transpose_mul]) i) j
  · intro v hv
    have algebra (s : ℝ) : v ⬝ᵥ (R A s *ᵥ v) = ((E A s)*ᵥ v) ⬝ᵥ ((E A s)*ᵥ v) := by
      rw [R,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    have hp (s : ℝ) : 0 < v ⬝ᵥ (R A s *ᵥ v) := by
      have hu := Matrix.isUnit_exp ℝ (s • A)
      have hn : E A s *ᵥ v ≠ 0 := by
        intro h
        exact hv ((mulVec_injective_iff_isUnit.mpr hu) (by rwa [mulVec_zero]))
      rw [algebra]
      apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((E A s*ᵥ v) i))
      exact Ne.symm (fun h => hn (dotProduct_self_eq_zero.mp h))
    have hi (k : ι) : IntegrableOn (fun s => ((R A s)*ᵥv) k) (Ici 0) :=
      integrable_finset_sum _ (fun j _ => (hf k j).mul_const (v j))
    have hq : IntegrableOn (fun s => v ⬝ᵥ (R A s *ᵥ v)) (Ici 0) :=
      integrable_finset_sum _ (fun i _ => (hi i).const_mul (v i))
    have hh : v ⬝ᵥ ((gramian A) *ᵥ v) = ∫ s in Ici 0, v ⬝ᵥ ((R A s) *ᵥ v) := by
      change ∑ i, v i*(∑ j, (∫ t in Ici 0, R A t i j)*v j) = ∫ s in Ici 0, ∑ i, v i*((R A s *ᵥ v) i)
      rw [integral_finset_sum Finset.univ (fun i _ => (hi i).const_mul (v i))]
      apply Finset.sum_congr rfl; intro i _
      rw [integral_const_mul]; congr 1
      simp only [Matrix.mulVec,dotProduct,integral_finset_sum Finset.univ (fun j _ => (hf i j).mul_const (v j)),integral_mul_const]
    rw [show star v = v by simp, hh]
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun s => (hp s).le)) hq).mpr
    have hfull : Function.support (fun s => v ⬝ᵥ (R A s *ᵥ v)) = univ :=
      Set.eq_univ_of_forall (fun s => (hp s).ne')
    simp [hfull, Real.volume_Ici]

/-- Existence in the Lyapunov computation used in Appendix I. -/
theorem hurwitz_lyapunov_exists (A : Matrix ι ι ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    ∃ W : Matrix ι ι ℝ, W.PosDef ∧ A.transpose*W+W*A = -1 :=
  ⟨gramian A, gramian_posDef A hA, gramian_equation A hA⟩

end Joint.CascadeGramian
end
end CombinedSource52

/-! Source module Joint.CascadeLagState -/
section CombinedSource53

/-! Physical serial lag realization, with states ordered from output to input.
The upper bidiagonal state matrix has one pole for each positive time constant.
No partial-fractions argument or distinctness assumption is used. -/
namespace Joint.CascadeLagState
noncomputable section
open Matrix Polynomial Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ}

def state (T : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
  (if i=j then -(T i)⁻¹ else 0) + (if i.val+1=j.val then (T i)⁻¹ else 0)
def input (T : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ := if i=Fin.last n then (T i)⁻¹ else 0
def output (K : ℝ) (i : Fin (n+1)) : ℝ := if i=0 then K else 0

/-- The diagonal gives all poles even when several time constants agree. -/
theorem charpoly (T : Fin (n+1) → ℝ) :
    (Complex.ofRealHom.mapMatrix (state T)).charpoly = ∏ i, (X-C (-(T i)⁻¹:ℂ)) := by
  have ht : (Complex.ofRealHom.mapMatrix (state T)).BlockTriangular id := by
    intro i j hij
    have hl : j.val < i.val := hij
    simp [RingHom.mapMatrix_apply,state,show i≠j by omega,show i.val+1≠j.val by omega]
  rw [charpoly_of_upperTriangular _ ht]
  congr 1; funext i
  simp [RingHom.mapMatrix_apply,state]

theorem hurwitz {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) {z : ℂ}
    (hz : (Complex.ofRealHom.mapMatrix (state T)).charpoly.eval z = 0) : z.re < 0 := by
  rw [charpoly,eval_prod] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  rw [hi,Complex.neg_re,Complex.ofReal_re]
  exact neg_lt_zero.mpr (inv_pos.mpr (hT i))

/-- A unit commanded equilibrium has every state coordinate equal to one. -/
theorem constant_state (T : Fin (n+1) → ℝ) :
    (state T).mulVec (fun _ => 1) = -(input T) := by
  ext i
  simp only [mulVec, dotProduct, mul_one, state, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Pi.neg_apply,input]
  by_cases h : i=Fin.last n
  · subst i
    simp [show ∀ j : Fin (n+1), ¬n+1=j.val by intro j; omega]
  · have hi : i.val < n := by by_contra! h'; exact h (Fin.ext (by rw [Fin.val_last]; omega))
    let j : Fin (n+1) := ⟨i.val+1,by omega⟩
    simp only [show ∀ k : Fin (n+1), (i.val+1=k.val) ↔ j=k by intro k; exact @Fin.ext_iff _ j k |>.symm]
    simp [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exp_nonnegative (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 ≤ NormedSpace.exp ℝ A i j := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have hn (k : ℕ) : ∀ i j, 0 ≤ (A^k) i j := by
    induction k with
    | zero => intro i j; simp only [pow_zero,Matrix.one_apply]; split <;> norm_num
    | succ k ih => intro i j; rw [pow_succ,Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A).map L.toAddMonoidHom L.continuous
  change HasSum (fun k : ℕ => (k.factorial:ℝ)⁻¹*(A^k) i j) (NormedSpace.exp ℝ A i j) at h
  rw [← h.tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (hn k i j)

/-- A nonnegative shift of the bidiagonal generator yields a positive flow. -/
theorem flow_nonnegative {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) {s : ℝ} (hs : 0 ≤ s)
    (i j : Fin (n+1)) : 0 ≤ CascadeZOH.flow (state T) s i j := by
  letI : SeminormedRing (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := Matrix.linftyOpNormedAlgebra
  let α : ℝ := ∑ k, (T k)⁻¹
  let A := state T
  let M := A+α • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hM : ∀ i j, 0 ≤ M i j := by
    intro i j
    by_cases h : i=j
    · subst j
      have he : (T i)⁻¹ ≤ α := Finset.single_le_sum (f:=fun k => (T k)⁻¹)
        (fun k _ => (inv_pos.mpr (hT k)).le) (Finset.mem_univ i)
      simpa [M,A,state] using sub_nonneg.mpr he
    · simp [M,A,state,h,Matrix.one_apply_ne h]; split
      · exact (inv_pos.mpr (hT i)).le
      · exact le_rfl
  let f := algebraMap ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have he : s • A = f (-(s*α)) + s • M := by
    dsimp only [f,M]; rw [Algebra.algebraMap_eq_smul_one,smul_add,smul_smul,neg_smul]; abel
  have hcomm : Commute (f (-(s*α))) (s • M) := Algebra.commutes _ _
  have hsplit : CascadeZOH.flow A s = Real.exp (-(s*α)) • NormedSpace.exp ℝ (s • M) := by
    unfold CascadeZOH.flow
    rw [he, Matrix.exp_add_of_commute ℝ _ _ hcomm, ← NormedSpace.map_exp ℝ f
      (continuous_algebraMap ℝ _) (-(s*α)), ← Real.exp_eq_exp_ℝ]
    exact (Algebra.smul_def _ _).symm
  rw [show state T = A from rfl,hsplit]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonnegative _ (fun i j => mul_nonneg hs (hM i j)) i j)

theorem impulse_nonnegative {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) {K s : ℝ}
    (hK : 0 ≤ K) (hs : 0 ≤ s) : 0 ≤ CascadeZOH.impulse (state T) (input T) (output K) s := by
  unfold CascadeZOH.impulse dotProduct
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · unfold output; split <;> positivity
  · unfold Matrix.mulVec dotProduct
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (flow_nonnegative hT hs i j)
    unfold input; split
    · exact (inv_pos.mpr (hT j)).le
    · exact le_rfl

private theorem impulse_deriv (A : Matrix ι ι ℝ) (B C : ι → ℝ) (s : ℝ) :
    HasDerivAt (CascadeZOH.impulse A B C) (CascadeZOH.impulse A (A.mulVec B) C s) s := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  let L : (Matrix ι ι ℝ) →ₗ[ℝ] ℝ := ∑ i, ∑ j, (C i * B j) • Matrix.entryLinearMap ℝ ℝ i j
  have he (M : Matrix ι ι ℝ) : L M = dotProduct C (M.mulVec B) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Matrix.entryLinearMap_apply,
      Matrix.mulVec,dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hf := (L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s
    (hasDerivAt_exp_smul_const A s)
  change HasDerivAt (fun x => L (CascadeZOH.flow A x)) (L (CascadeZOH.flow A s*A)) s at hf
  simpa only [he, ← Matrix.mulVec_mulVec, CascadeZOH.impulse] using hf

private theorem impulse_tendsto_zero (A : Matrix ι ι ℝ) (B C : ι → ℝ)
    (hA : ∀ z : ℂ, (Complex.ofRealHom.mapMatrix A).charpoly.eval z = 0 → z.re < 0) :
    Tendsto (CascadeZOH.impulse A B C) atTop (𝓝 0) := by
  let Ac := Complex.ofRealHom.mapMatrix A
  let Bc := fun i => (B i : ℂ)
  let Cc := fun i => (C i : ℂ)
  have he (s : ℝ) : CascadeDecay.physicalImpulse Ac Bc Cc s = CascadeZOH.impulse A B C s := by
    unfold CascadeDecay.physicalImpulse
    rw [show Ac = Complex.ofRealHom.mapMatrix A from rfl, ← CascadeDecay.complexified_flow]
    simp only [Bc, Cc, CascadeZOH.impulse,CascadeZOH.flow,RingHom.mapMatrix_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  obtain ⟨V,η,_,hη,hb⟩ := CascadeDecay.hurwitz_impulse_bound Ac Bc Cc hA
  have htop : Tendsto (fun s : ℝ => V*Real.exp (-(η*s))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    simpa only [Function.comp_def, neg_mul, mul_zero] using hl.const_mul V
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ htop
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [Real.norm_eq_abs,← he]
  exact hb s hs

/-- The area under the actual matrix impulse equals the specified gain. -/
theorem impulse_mass {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) (K : ℝ) :
    ∫ s in Ici 0, CascadeZOH.impulse (state T) (input T) (output K) s = K := by
  let A := state T
  let e : Fin (n+1) → ℝ := fun _ => 1
  let C := @output n K
  have hA := fun z hz => @hurwitz n T hT z hz
  have hd (s : ℝ) : HasDerivAt (fun s => -CascadeZOH.impulse A e C s)
      (CascadeZOH.impulse A (input T) C s) s := by
    have h := (impulse_deriv A e C s).neg
    have he : A.mulVec e = -input T := constant_state T
    rw [he] at h
    simpa only [CascadeZOH.impulse,Matrix.mulVec_neg,dotProduct_neg,neg_neg] using h
  have hg := (CascadeZOH.hurwitz_physical_data A (input T) C (show (0:ℝ)<1 by norm_num) hA).2.1
  have ht := (impulse_tendsto_zero A e C hA).neg
  rw [neg_zero] at ht
  rw [integral_Ici_eq_integral_Ioi,MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hd s) (hg.mono_set Ioi_subset_Ici_self) ht]
  simp [CascadeZOH.impulse, CascadeZOH.flow, NormedSpace.exp_zero, A, e, C, output, dotProduct]

/-- Positive-cascade synthesis in the actual arbitrary-order state realization.
Both sampled-state stability and the exact phase weight hypotheses are derived. -/
theorem canonical_half {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) {K H θ : ℝ}
    (hK : 0 < K) (hH : 0 < H) (hθ : 0 ≤ θ) :
    let A := state T
    let B := input T
    let C := @output n K
    let F := Complex.ofRealHom.mapMatrix (CascadeZOH.flow A H)
    let b : Matrix (Fin (n+1)) Unit ℂ := fun i _ => CascadeZOH.holdInput A B H i
    let c : Matrix Unit (Fin (n+1)) ℂ := fun _ i => CascadeZOH.phaseRow A C H θ i
    let d : Matrix Unit Unit ℂ := fun _ _ => CascadeZOH.phaseDirect A B C H θ
    CascadeFeedback.returnNorm (CascadeFeedback.loop (CascadeHeld.coeff (CascadeZOH.impulse A B C) H θ) K 0) = 1/2 ∧
      ∀ ν : ℕ, Article15.SchurStable (Article15.closurePolynomial (F.charpoly * CascadeFeedback.controllerDen 0)
        ((Polynomial.C (K:ℂ)⁻¹ * Article15.phaseNumerator F b c d) * CascadeFeedback.controllerNum) ν) := by
  obtain ⟨hs,hg,_⟩ := CascadeZOH.hurwitz_physical_data (state T) (input T) (output K) hH (fun _ => hurwitz hT)
  have he := CascadeFeedback.continuous_positive_synthesis hH hθ _ hg
    (fun s hs => impulse_nonnegative hT hK.le hs) ((impulse_mass hT K).symm ▸ hK)
  dsimp only at he
  rw [impulse_mass hT K] at he
  exact ⟨he.2, fun ν => CascadeSynthesis.closed_from_samples _ _ _ _ hs _
    (CascadeZOH.physical_pulse _ _ _ hH hθ) le_rfl he.1 ν⟩

/-- Complete retained state, including the predictor and delay register, for any
finite order and positive time constants at every constant real delay. -/
theorem canonical_all_real_delays {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) {K H τ : ℝ}
    (hK : 0 < K) (hH : 0 < H) (hτ : 0 ≤ τ) :
    Common.ExponentiallyStable (CascadeDesign.closed (state T) (input T) (output K) H
      (Transport.phase H τ) K 0 (Transport.frameLag H τ)) := by
  have hm := impulse_mass hT K
  simpa only [hm] using CascadeDesign.positive_all_real_delays (state T) (input T) (output K)
    hH hτ (fun _ => hurwitz hT) (fun _ hs => impulse_nonnegative hT hK.le hs) (hm.symm ▸ hK)

private theorem telescope {m : ℕ} (a : Fin m → ℂ) (v : Fin (m+1) → ℂ)
    (h : ∀ i : Fin m, a i*v i.castSucc=v i.succ) : (∏ i, a i)*v 0 = v (Fin.last m) := by
  induction m with
  | zero => simp only [Fin.prod_univ_zero,one_mul]; rfl
  | succ m ih =>
    have he := ih (fun i => a i.succ) (fun j => v j.succ) (fun i => h i.succ)
    rw [Fin.prod_univ_succ]
    calc
      _ = (∏ i : Fin m, a i.succ)*(a 0*v 0) := by ring
      _ = _ := by rw [show a 0*v 0 = v (0:Fin (m+1)).succ from h 0]; exact he

private def extend (x : Fin (n+1) → ℂ) (i : Fin ((n+1)+1)) : ℂ :=
  if h : i.val < n+1 then x ⟨i.val,h⟩ else 1

/-- The state-space resolvent gives the exact transfer K/prod(1+s*T_i).
The statement applies to every complex s where the resolvent exists. -/
theorem rational_transfer {T : Fin (n+1) → ℝ} (hT : ∀ i, 0 < T i) (K : ℝ) (s : ℂ)
    (hn : IsUnit (s • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - Complex.ofRealHom.mapMatrix (state T)).det) :
    dotProduct (fun i => (output K i:ℂ))
      (((s • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - Complex.ofRealHom.mapMatrix (state T))⁻¹).mulVec
        (fun i => (input T i:ℂ))) = (K:ℂ)/∏ i, (1+s*(T i:ℂ)) := by
  have cast_ite (p : Prop) [Decidable p] (u v : ℝ) : ((if p then u else v : ℝ):ℂ) = if p then (u:ℂ) else (v:ℂ) := by split <;> rfl
  let A := Complex.ofRealHom.mapMatrix (state T)
  let M := s • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)-A
  let b := fun i => (input T i:ℂ)
  let x := M⁻¹.mulVec b
  have he : M.mulVec x=b := by dsimp only [x]; rw [mulVec_mulVec,mul_nonsing_inv _ hn,one_mulVec]
  change (s • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)-A).mulVec x=b at he
  rw [sub_mulVec,smul_mulVec_assoc,one_mulVec] at he
  have hr (i : Fin (n+1)) : (1+s*(T i:ℂ))*extend x i.castSucc=extend x i.succ := by
    have hi := congrFun he i
    change s*x i-(A.mulVec x) i=b i at hi
    have hne : (T i:ℂ) ≠ 0 := by exact_mod_cast (hT i).ne'
    simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply,Complex.ofRealHom_eq_coe,
      Matrix.mulVec,dotProduct,state,Complex.ofReal_add, cast_ite,Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_inv, add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,b,input,Fin.castSucc_mk] at hi
    by_cases h : i.val<n
    · let j : Fin (n+1) := ⟨i.val+1,by omega⟩
      have hi' : i ≠ Fin.last n := by intro hl; subst i; simp at h
      have hj (k : Fin (n+1)) : (↑i+1=k.val) ↔ j=k := @Fin.ext_iff _ j k |>.symm
      simp only [hj,Finset.sum_ite_eq,Finset.mem_univ,if_true,hi',if_false] at hi
      simp only [extend, Fin.coe_castSucc,Fin.is_lt,dif_pos,Fin.eta,Fin.val_succ,show i.val+1<n+1 by omega]
      change (1+s*(T i:ℂ))*x i=x j
      field_simp [hne] at hi
      linear_combination hi
    · have hlast : i=Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      subst i
      simp only [Fin.val_last, show ∀ k : Fin (n+1), n+1≠k.val by intro k; omega, if_false,
        Finset.sum_const_zero,add_zero,if_pos rfl] at hi
      simp only [extend,Fin.coe_castSucc,Fin.is_lt,dif_pos,Fin.eta,Fin.val_succ,Fin.val_last,
        lt_irrefl,Nat.lt_succ_self,dif_neg,not_false_eq_true,not_lt.mpr le_rfl]
      change (1+s*(T (Fin.last n):ℂ))*x (Fin.last n)=1
      simp only [if_true] at hi
      field_simp [hne] at hi
      linear_combination hi
  have h0 := telescope (fun i => 1+s*(T i:ℂ)) (extend x) hr
  simp [extend] at h0
  change (∑ i, (output K i:ℂ)*x i) = _
  simp only [output, cast_ite, Complex.ofReal_zero, ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hd : (∏ i, (1+s*(T i:ℂ))) ≠ 0 := by intro hz; rw [hz,zero_mul] at h0; exact zero_ne_one h0
  apply (eq_div_iff hd).mpr
  linear_combination (K:ℂ)*h0

end
end Joint.CascadeLagState
end CombinedSource53

/-! Source module Joint.CascadeLagStrict -/
section CombinedSource54

/-! A nonzero analytic, nonnegative impulse cannot vanish on a whole hold bin.
This gives the strict phase gain off DC directly for a physical state realization. -/
namespace Joint.CascadeLagStrict
noncomputable section
open Matrix Set MeasureTheory Filter
open scoped Topology

/-- The measured impulse of a real finite-dimensional state model is analytic. -/
theorem impulse_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B C : ι → ℝ) :
    AnalyticOnNhd ℝ (CascadeZOH.impulse A B C) univ := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  let L : (Matrix ι ι ℝ) →ₗ[ℝ] ℝ := ∑ i, ∑ j, (C i * B j) • Matrix.entryLinearMap ℝ ℝ i j
  have he (M : Matrix ι ι ℝ) : L M = dotProduct C (M.mulVec B) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Matrix.entryLinearMap_apply,
      Matrix.mulVec,dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let mulA := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  intro s _
  have hi : AnalyticAt ℝ ((NormedSpace.exp ℝ) ∘ mulA) s :=
    (NormedSpace.exp_analytic (𝕂:=ℝ) (mulA s)).comp (mulA.analyticAt s)
  have h := (L.toContinuousLinearMap.analyticAt _).comp hi
  change AnalyticAt ℝ (fun x => L (CascadeZOH.flow A x)) s at h
  simpa only [he,CascadeZOH.impulse] using h

/-- Every nonempty positive interval has positive mass for a nonnegative analytic
impulse of positive DC gain, even if it has isolated zeros in the interval. -/
theorem interval_mass_pos {g : ℝ → ℝ} (ha : AnalyticOnNhd ℝ g univ)
    (hi : IntegrableOn g (Ici 0)) (hn : ∀ s ∈ Ici 0, 0 ≤ g s)
    (hm : 0 < ∫ s in Ici 0, g s) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) :
    0 < ∫ s in Ico a b, g s := by
  rw [integral_Ico_eq_integral_Ioo]
  have hsub : Ioo a b ⊆ Ici 0 := fun _ h => h0.trans h.1.le
  have hsup : (Function.support g ∩ Ioo a b).Nonempty := by
    by_contra hh
    obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hab
    have he : g =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      by_contra h
      exact hh ⟨x,h,hx⟩
    have heq := ha.eq_of_eventuallyEq analyticOnNhd_const he
    rw [heq] at hm
    simp at hm
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (ha x (mem_univ _)).continuousAt
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hi.mono_set hsub)).mpr
  · exact (hc.isOpen_support.inter isOpen_Ioo).measure_pos volume hsup
  · apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ (fun x hx => hn x (hsub hx))

/-- No individual nonzero frequency can attain the DC gain of a positive
rational phase response. The assumptions concern the continuous impulse alone. -/
theorem analytic_off_dc {g : ℝ → ℝ} (ha : AnalyticOnNhd ℝ g univ)
    (hi : IntegrableOn g (Ici 0)) (hn : ∀ s ∈ Ici 0, 0 ≤ g s)
    (hm : 0 < ∫ s in Ici 0, g s) {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ)
    {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ 1) :
    ‖∑' j : ℕ, (CascadeHeld.coeff g H θ j:ℂ)*z^j‖ < ∫ s in Ici 0, g s := by
  have hsum := CascadeHeld.coeff_hasSum hH hθ g hi
  have ht (m : ℕ) : 0 < CascadeHeld.coeff g H θ (m+1) := by
    apply interval_mass_pos ha hi hn hm
    · exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) hθ) hH.le
    · simp only [CascadeHeld.edge,Nat.cast_succ]; nlinarith
  exact lt_of_lt_of_eq (CascadeHeld.strict_phase_of_two_taps _ hsum.summable
    (CascadeHeld.coeff_nonneg hH hθ g hn) (ht 0) (ht 1) hz hne) hsum.tsum_eq

/-- The result used at the historical endpoint for every positive-time-constant
cascade in its actual continuous matrix realization. -/
theorem positive_off_dc {n : ℕ} {T : Fin (n+1) → ℝ} (hT : ∀ i, 0<T i) {K H θ : ℝ}
    (hK : 0<K) (hH : 0<H) (hθ : 0≤θ) {z : ℂ} (hz : ‖z‖=1) (hne : z≠1) :
    ‖∑' j : ℕ, (CascadeHeld.coeff (CascadeZOH.impulse (CascadeLagState.state T)
      (CascadeLagState.input T) (CascadeLagState.output K)) H θ j:ℂ) * z^j‖ < K := by
  have hm := CascadeLagState.impulse_mass hT K
  have hi := (CascadeZOH.hurwitz_physical_data (CascadeLagState.state T) (CascadeLagState.input T)
    (CascadeLagState.output K) hH (fun _ => CascadeLagState.hurwitz hT)).2.1
  simpa only [hm] using analytic_off_dc (impulse_analytic _ _ _) hi
    (fun s hs => CascadeLagState.impulse_nonnegative hT hK.le hs) (hm.symm ▸ hK) hH hθ hz hne

end
end Joint.CascadeLagStrict
end CombinedSource54

/-! Source module Joint.CascadeNominal -/
section CombinedSource55

/-! Frequency equations of the separate nominal predictor blocks, including
the original summing junction and the one-frame model-output register. -/
namespace Joint.CascadeNominal

/-- Exact one-period pole of the nominal physical lag with T = H / log 2. -/
theorem nominal_held_pole {H : ℝ} (hH : 0 < H) :
    Real.exp (-H / (H / Real.log 2)) = 1/2 := by
  have he : -H / (H / Real.log 2) = -Real.log 2 := by field_simp <;> ring
  rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The normalized slow filter denominator Q/a. -/
def slowDen (t : ℝ) (x : ℂ) : ℂ := 23 + (t : ℂ) - (19 + (t : ℂ)) * x

theorem slow_controller_parameter {t : ℝ} (ht : 0 ≤ t) (x : ℂ) :
    let a : ℂ := 4 / (20 + (t : ℂ))
    ((4 + 3*a) + (a-4)*x) / a = slowDen t x := by
  dsimp only
  have hn : (20 : ℂ) + (t:ℂ) ≠ 0 := by exact_mod_cast (show (20:ℝ)+t ≠ 0 by linarith)
  unfold slowDen
  field_simp [hn]; ring

/-- Plant command from the individual nominal filter, fast model and summing junction
with an arbitrary externally returned measurement. Only the closed-disk bound is needed. -/
theorem command_from_blocks {t : ℝ} (ht : 0 ≤ t) {x K r v r₂ yfast yslow u : ℂ}
    (hx : ‖x‖ ≤ 1) (hsum : r₂ = r + v + yfast - x*yfast - yslow)
    (hslow : slowDen t x * yslow = (3+x)*r₂)
    (hcommand : K*u = (2-x)*yslow)
    (hfast : (2-x)*yfast = x*(K*u)) :
    yfast = x*yslow ∧ K*u = CascadeGain.num x / CascadeGain.den t x * (r+v) := by
  have h2 : (2 : ℂ)-x ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hx
    norm_num at hx
  have hfy : yfast = x*yslow := by
    apply mul_left_cancel₀ h2
    rw [hfast,hcommand]; ring
  refine ⟨hfy,?_⟩
  have hd := CascadeGain.den_ne_zero hx ht
  have he : CascadeGain.den t x * yslow = (3+x)*(r+v) := by
    rw [hsum,hfy] at hslow
    unfold slowDen at hslow
    unfold CascadeGain.den CascadeGain.baseDen
    linear_combination hslow
  rw [hcommand]
  field_simp [hd]
  unfold CascadeGain.num
  linear_combination (2-x)*he

/-- The homogeneous port equations have no nonzero nominal signal anywhere in
the closed delay-variable disk, even when the plant command output is ignored. -/
theorem homogeneous_ports {t : ℝ} (ht : 0 ≤ t) {x K r₂ yfast yslow u : ℂ}
    (hx : ‖x‖ ≤ 1) (hK : K ≠ 0) (hsum : r₂ = yfast - x*yfast - yslow)
    (hslow : slowDen t x * yslow = (3+x)*r₂)
    (hcommand : K*u = (2-x)*yslow)
    (hfast : (2-x)*yfast = x*(K*u)) :
    u = 0 ∧ yslow = 0 ∧ yfast = 0 ∧ r₂ = 0 := by
  have ⟨hf,hu⟩ := command_from_blocks (K:=K) (r:=0) (v:=0) ht hx (by simpa using hsum)
    hslow hcommand hfast
  simp at hu
  have h2 : (2 : ℂ)-x ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hx
    norm_num at hx
  have u0 := hu.resolve_left hK
  have hy : yslow = 0 := (mul_eq_zero.mp (by simpa [u0] using hcommand.symm)).resolve_left h2
  exact ⟨u0,hy,by simp [hf,hy],by simp [hsum,hf,hy]⟩

end Joint.CascadeNominal
end CombinedSource55

/-! Source module Joint.CascadeObstruction -/
section CombinedSource56

/-! Large-delay obstruction for a fixed scalar measured-return channel.
The retained characteristic polynomial has the form X^d p − J. -/
noncomputable section
namespace Joint.CascadeObstruction
open Polynomial Complex Filter
open scoped Topology

private theorem factor_re {z r : ℂ} (hz : ‖z‖ = 1) (hr : ‖r‖ < 1) :
    1 < 2 * (z / (z-r)).re := by
  have hn : z-r ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, hz] at hr; linarith)
  have hden := Complex.normSq_pos.mpr hn
  have hzn : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
  have hrn : Complex.normSq r < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg r]
  rw [Complex.div_re, ← add_div, ← mul_div_assoc, lt_div_iff₀ hden]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at *
  nlinarith

private def product (s : Multiset ℂ) : ℂ[X] := (s.map (fun r => X - C r)).prod

private theorem product_log_bound (s : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hs : ∀ r ∈ s, ‖r‖ < 1) :
    (product s).eval z ≠ 0 ∧
      (s.card : ℝ) ≤ 2 * (z * (product s).derivative.eval z / (product s).eval z).re ∧
      (0 < s.card → (s.card : ℝ) < 2 * (z * (product s).derivative.eval z / (product s).eval z).re) := by
  induction s using Multiset.induction_on with
  | empty => simp [product]
  | cons r s ih =>
    have hr := hs r (by simp)
    have hne : z-r ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, hz] at hr; linarith)
    obtain ⟨hp, hb, _⟩ := ih (fun a ha => hs a (by simp [ha]))
    have hprod : product (r ::ₘ s) = (X-C r)*product s := by simp [product]
    simp only [hprod, eval_mul, eval_sub, eval_X, eval_C]
    refine ⟨mul_ne_zero hne hp, ?_⟩
    rw [derivative_mul]
    simp only [map_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C]
    have he : z * ((product s).eval z + (z-r) * (product s).derivative.eval z) /
        ((z-r) * (product s).eval z) =
        z / (z-r) + z * (product s).derivative.eval z / (product s).eval z := by
      field_simp [hne,hp] <;> ring
    rw [he, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have strict := factor_re hz hr
    constructor
    · linarith
    · intro _
      linarith

/-- Every Schur polynomial obeys the boundary logarithmic derivative bound. -/
theorem schur_boundary_log_bound {f : ℂ[X]} (hs : ∀ r : ℂ, f.eval r = 0 → ‖r‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (f.natDegree : ℝ) ≤ 2 * (z * f.derivative.eval z / f.eval z).re ∧
      (0 < f.natDegree → (f.natDegree : ℝ) < 2 * (z * f.derivative.eval z / f.eval z).re) := by
  have hf : f ≠ 0 := by
    intro e
    simpa [e] using hs 1 (by simp [e])
  have hc := leadingCoeff_ne_zero.mpr hf
  have he : f = C f.leadingCoeff * product f.roots :=
    eq_prod_roots_of_splits_id (IsAlgClosed.splits f)
  have hcard : f.natDegree = f.roots.card := by
    simpa using natDegree_eq_card_roots (IsAlgClosed.splits f)
  have ⟨hn, hb⟩ := product_log_bound f.roots hz (fun r hr => hs r (isRoot_of_mem_roots hr))
  have hdf : f.derivative.eval z = f.leadingCoeff * (product f.roots).derivative.eval z := by
    calc f.derivative.eval z = (C f.leadingCoeff * product f.roots).derivative.eval z :=
           congrArg (fun q : ℂ[X] => q.derivative.eval z) he
         _ = _ := by simp [derivative_mul]
  have hef : f.eval z = f.leadingCoeff * (product f.roots).eval z := by
    calc f.eval z = (C f.leadingCoeff * product f.roots).eval z := congrArg (eval z) he
         _ = _ := by simp
  rw [hcard, hdf, hef]
  have heq : z * (f.leadingCoeff * (product f.roots).derivative.eval z) /
      (f.leadingCoeff * (product f.roots).eval z) =
        z * (product f.roots).derivative.eval z / (product f.roots).eval z := by
    field_simp <;> ring
  simpa only [heq] using hb

/-- At a unit-circle root of p, the allowable whole-frame delay is bounded
in terms of p and J evaluated at that root. -/
theorem unit_pole_delay_bound {p J : ℂ[X]} (hp : p ≠ 0)
    (hdeg : J.natDegree ≤ p.natDegree) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z = 0) {d : ℕ} (hd : 0 < d)
    (hs : ∀ r : ℂ, (X^d * p-J).eval r = 0 → ‖r‖ < 1) :
    J.eval z ≠ 0 ∧ (d : ℝ) + p.natDegree <
      2 * (‖p.derivative.eval z‖ + ‖J.derivative.eval z‖) / ‖J.eval z‖ := by
  have hj : J.eval z ≠ 0 := by
    intro he
    have := hs z (by simp [hpz,he])
    linarith
  have hdg : J.natDegree < (X^d*p).natDegree := by rw [natDegree_X_pow_mul d hp]; omega
  have hpos : 0 < (X^d*p-J).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hdg,natDegree_X_pow_mul d hp]
    omega
  have hb := (schur_boundary_log_bound hs hz).2 hpos
  rw [natDegree_sub_eq_left_of_natDegree_lt hdg,natDegree_X_pow_mul d hp] at hb
  simp only [Nat.cast_add, map_sub, derivative_mul, derivative_X_pow,
    eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hpz, mul_zero,
    zero_add, zero_sub] at hb
  have hu : (z * (z ^ d * p.derivative.eval z - J.derivative.eval z) / -J.eval z).re ≤
      (‖p.derivative.eval z‖ + ‖J.derivative.eval z‖) / ‖J.eval z‖ := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_div, norm_neg, norm_mul, hz, one_mul]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ‖z^d*p.derivative.eval z‖ + ‖J.derivative.eval z‖ := norm_sub_le _ _
      _ = _ := by simp [norm_mul, norm_pow, hz]
  refine ⟨hj, ?_⟩
  rw [mul_div_assoc]
  linarith

/-- Failure of strict Schur stability at all sufficiently large integer delays. -/
theorem eventually_not_schur_of_unit_pole {p J : ℂ[X]} (hp : p ≠ 0)
    (hdeg : J.natDegree ≤ p.natDegree) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z = 0) :
    ∀ᶠ d : ℕ in atTop, ¬ (∀ r : ℂ, (X^d*p-J).eval r = 0 → ‖r‖ < 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (‖p.derivative.eval z‖ + ‖J.derivative.eval z‖) /
      ‖J.eval z‖)
  filter_upwards [eventually_ge_atTop (m+1)] with d hd hs
  have h := (unit_pole_delay_bound hp hdeg hz hpz (show 0 < d by omega) hs).2
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast (show m ≤ d by omega)
  linarith [Nat.cast_nonneg (α := ℝ) p.natDegree]
private theorem product_perturbation_bound (s : Multiset ℂ) {u v : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ r ∈ s, ‖v-r‖ ≤ b * ‖u-r‖) :
    ‖(product s).eval v‖ ≤ b ^ s.card * ‖(product s).eval u‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [product]
  | cons r s ih =>
    have hr := hs r (by simp)
    have hh := ih (fun a ha => hs a (by simp [ha]))
    have hprod : product (r ::ₘ s) = (X-C r)*product s := by simp [product]
    simp only [hprod, eval_mul, eval_sub, eval_X, eval_C, norm_mul, Multiset.card_cons,
      pow_succ]
    calc
      _ ≤ (b * ‖u-r‖) * (b ^ s.card * ‖(product s).eval u‖) :=
        mul_le_mul hr hh (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
      _ = _ := by ring

/-- Root factorization controls changes in the value of a Schur polynomial
when evaluated at two exterior points. Only the base point must be exterior. -/
theorem schur_exterior_perturbation {f : ℂ[X]}
    (hs : ∀ r : ℂ, f.eval r = 0 → ‖r‖ < 1) {u : ℂ} (hu : 1 < ‖u‖) (v : ℂ) :
    ‖f.eval v‖ ≤ (1 + ‖v-u‖ / (‖u‖-1))^f.natDegree * ‖f.eval u‖ := by
  have hud : 0 < ‖u‖-1 := by linarith
  let b := 1 + ‖v-u‖ / (‖u‖-1)
  have hbase : 0 ≤ b := by dsimp [b]; positivity
  have hp := product_perturbation_bound f.roots (u := u) (v := v) hbase (by
    intro r hr
    have hrs := hs r (isRoot_of_mem_roots hr)
    have hd : ‖u‖-1 ≤ ‖u-r‖ := by linarith [norm_sub_norm_le u r]
    have hdist : ‖v-u‖ ≤ (‖v-u‖ / (‖u‖-1)) * ‖u-r‖ := by
      calc ‖v-u‖ = (‖v-u‖ / (‖u‖-1)) * (‖u‖-1) :=
        (div_mul_cancel₀ _ (by linarith : ‖u‖-1 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have ht : ‖v-r‖ ≤ ‖v-u‖ + ‖u-r‖ := norm_sub_le_norm_sub_add_norm_sub v u r
    dsimp [b]; nlinarith)
  have hd : f.natDegree = f.roots.card := by
    simpa using natDegree_eq_card_roots (IsAlgClosed.splits f)
  have he (z : ℂ) : f.eval z = f.leadingCoeff * (product f.roots).eval z := by
    calc f.eval z = (C f.leadingCoeff * product f.roots).eval z :=
           congrArg (eval z) (eq_prod_roots_of_splits_id (IsAlgClosed.splits f))
         _ = _ := by simp
  rw [hd, he v, he u, norm_mul, norm_mul]
  convert mul_le_mul_of_nonneg_left hp (norm_nonneg f.leadingCoeff) using 1
  dsimp [b]
  ring

/-- An exterior open pole also prevents Schur stability at all sufficiently
large delays, including repeated poles. The proof compares polynomial values
at two nearby points, using the product over all stable roots. -/
theorem eventually_not_schur_of_exterior_pole {p J : ℂ[X]} (hp : p ≠ 0)
    (hdeg : J.natDegree ≤ p.natDegree) {u : ℂ} (hu : 1 < ‖u‖) (hpu : p.eval u = 0) :
    ∀ᶠ d : ℕ in atTop, ¬ (∀ r : ℂ, (X^d*p-J).eval r = 0 → ‖r‖ < 1) := by
  let b : ℂ → ℝ := fun v => 1 + ‖v-u‖ / (‖u‖-1)
  have hc : Continuous b := by dsimp [b]; fun_prop
  have hnear : {v | b v < ‖v‖} ∈ 𝓝 u :=
    (isOpen_lt hc continuous_norm).mem_nhds (by simpa [b] using hu)
  have hne : ∃ v, b v < ‖v‖ ∧ p.eval v ≠ 0 := by
    by_contra! h
    apply (infinite_of_mem_nhds u hnear)
    exact (finite_setOf_isRoot hp).subset (fun v hv => h v hv)
  obtain ⟨v, hv, hpv⟩ := hne
  have hb : 1 ≤ b v := by
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by linarith))
  have hb₀ : 0 < b v := by linarith
  have hg := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb₀).mpr hv)
  have hn := hg.atTop_mul_const (norm_pos_iff.mpr hpv)
  filter_upwards [hn.eventually_gt_atTop (‖J.eval v‖ + b v ^ p.natDegree * ‖J.eval u‖),
    eventually_gt_atTop (0 : ℕ)] with d hex hd hs
  have hdg : J.natDegree < (X^d*p).natDegree := by rw [natDegree_X_pow_mul d hp]; omega
  have hupp := schur_exterior_perturbation hs hu v
  rw [natDegree_sub_eq_left_of_natDegree_lt hdg,natDegree_X_pow_mul d hp, pow_add] at hupp
  simp only [eval_sub,eval_mul,eval_pow,eval_X,hpu,mul_zero,zero_sub,norm_neg] at hupp
  change ‖v ^ d * p.eval v - J.eval v‖ ≤ (b v ^ p.natDegree * b v ^ d) * ‖J.eval u‖ at hupp
  have htri := norm_sub_norm_le (v^d * p.eval v) (J.eval v)
  rw [norm_mul, norm_pow] at htri
  change ‖J.eval v‖ + b v ^ p.natDegree * ‖J.eval u‖ < (‖v‖ / b v)^d * ‖p.eval v‖ at hex
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hb₀ d)] at hex
  have hjv : ‖J.eval v‖ ≤ ‖J.eval v‖ * b v ^ d :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hb)
  nlinarith

/-- A root of the opened polynomial on or beyond the unit circle rules out a
fixed all-delay design in the complete retained characteristic polynomial. -/
theorem eventually_not_schur_of_open_pole {p J : ℂ[X]} (hp : p ≠ 0)
    (hdeg : J.natDegree ≤ p.natDegree) {z : ℂ} (hz : 1 ≤ ‖z‖) (hpz : p.eval z = 0) :
    ∀ᶠ d : ℕ in atTop, ¬ (∀ r : ℂ, (X^d*p-J).eval r = 0 → ‖r‖ < 1) := by
  rcases hz.eq_or_lt with he | he
  · exact eventually_not_schur_of_unit_pole hp hdeg he.symm hpz
  · exact eventually_not_schur_of_exterior_pole hp hdeg he hpz

end Joint.CascadeObstruction
end
end CombinedSource56

/-! Source module Joint.CascadeSampling -/
section CombinedSource57

/-! A physical continuous-time pole survives the exact held update and arbitrary
downstream coupling to a finite-dimensional controller when its scalar measurement is open. -/
noncomputable section
namespace Joint.CascadeSampling

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every physical pole gives the indicated eigenvalue of the exact matrix exponential. -/
theorem held_pole (A : Matrix ι ι ℂ) {s : ℂ} (hs : A.charpoly.eval s = 0)
    {H : ℝ} (hH : 0 < H) :
    (NormedSpace.exp ℂ ((H : ℂ) • A)).charpoly.eval (Complex.exp ((H : ℂ) * s)) = 0 := by
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  let u := Units.mk0 (H : ℂ) hn
  have hu : u • s ∈ spectrum ℂ (u • A) :=
    spectrum.smul_mem_smul_iff.mpr ((Article15.mem_spectrum_iff_charpoly_eval A s).mpr hs)
  have he := spectrum.exp_mem_exp ((H : ℂ) • A) hu
  rw [← Complex.exp_eq_exp_ℂ] at he
  exact (Article15.mem_spectrum_iff_charpoly_eval _ _).mp he

/-- The measured-return cut leaves the physical plant on the diagonal, regardless of controller dynamics. -/
theorem opened_nondamping_pole (A : Matrix ι ι ℂ) {s : ℂ} (hs : A.charpoly.eval s = 0)
    (hreal : 0 ≤ s.re) {H : ℝ} (hH : 0 < H) (coupling : Matrix ι κ ℂ)
    (controller : Matrix κ κ ℂ) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧
      (Matrix.fromBlocks (NormedSpace.exp ℂ ((H : ℂ) • A)) coupling 0 controller).charpoly.eval z = 0 := by
  refine ⟨Complex.exp ((H : ℂ) * s), ?_, ?_⟩
  · rw [Complex.norm_exp, Real.one_le_exp_iff]
    simpa [Complex.mul_re] using mul_nonneg hH.le hreal
  · rw [Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.eval_mul, held_pole A hs hH, zero_mul]

end Joint.CascadeSampling
end
end CombinedSource57

/-! Source module Joint.CascadePhysical -/
section CombinedSource58

/-! Composition from the actual continuous physical state matrix to eventual
failure of the retained scalar delayed-feedback state realization. -/
noncomputable section
namespace Joint.CascadePhysical
open Filter Article15
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- At every sufficiently long whole-frame delay the retained state matrix of any
such controller fails the Schur test. The loop may have arbitrary finite controller
dimension, coupling, and signed scalar port matrices, including feedthrough. -/
theorem continuous_pole_eventual_failure
    (A : Matrix ι ι ℂ) {s : ℂ} (hs : A.charpoly.eval s = 0)
    (hreal : 0 ≤ s.re) {H : ℝ} (hH : 0 < H) (coupling : Matrix ι κ ℂ)
    (controller : Matrix κ κ ℂ) (B : Matrix (ι ⊕ κ) Unit ℂ)
    (C : Matrix Unit (ι ⊕ κ) ℂ) (D : Matrix Unit Unit ℂ) :
    let M := Matrix.fromBlocks (NormedSpace.exp ℂ ((H : ℂ) • A)) coupling 0 controller
    ∀ᶠ ν : ℕ in atTop, ¬ SchurStable (retainedClosure M B C D ν).charpoly := by
  dsimp only
  let M := Matrix.fromBlocks (NormedSpace.exp ℂ ((H : ℂ) • A)) coupling 0 controller
  obtain ⟨z,hz,hpole⟩ := CascadeSampling.opened_nondamping_pole A hs hreal hH coupling controller
  have he := CascadeObstruction.eventually_not_schur_of_open_pole M.charpoly_monic.ne_zero
    (phaseNumerator_natDegree_le M B C D) hz hpole
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro ν hν
  change ¬ SchurStable (retainedClosure M B C D ν).charpoly
  rw [retainedClosure_charpoly]
  exact hN (ν+1) (by omega)

end Joint.CascadePhysical
end
end CombinedSource58

/-! Source module Joint.CellModes -/
section CombinedSource59
namespace Joint.CellModes
/-- Each visited transport cell contributes one frame factor in a nonzero mode. -/
theorem propagate {k : ℕ} (v : Fin (k+1) → ℂ) (z y : ℂ)
    (first : z*v 0=y) (next : ∀ i : Fin k, z*v i.succ=v i.castSucc)
    (i : Fin (k+1)) : z^(i.val+1)*v i=y := by
  induction i using Fin.induction with
  | zero => simpa using first
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, mul_assoc, next]
    exact ih
theorem last_cell {k : ℕ} (v : Fin (k+1) → ℂ) (z y : ℂ)
    (first : z*v 0=y) (next : ∀ i : Fin k, z*v i.succ=v i.castSucc) :
    z^(k+1)*v (Fin.last k)=y := by simpa using propagate v z y first next (Fin.last k)
theorem zero_cells {k : ℕ} (v : Fin (k+1) → ℂ) {z : ℂ} (hz : z ≠ 0)
    (first : z*v 0=0) (next : ∀ i : Fin k, z*v i.succ=v i.castSucc) : v=0 := by
  funext i
  exact (mul_eq_zero.mp (propagate v z 0 first next i)).resolve_left (pow_ne_zero _ hz)
end Joint.CellModes
end CombinedSource59

/-! Source module Joint.ChainPhysical -/
section CombinedSource60

/-! Exact held chain in free-output polynomial coordinates.  If the order is n
and the current free output is p, its output under a constant u at time t is
p(t) + k u t^n, where k = K/n! in physical time or k = K H^n/n! in
normalized frame time. At the next sampling instant we store the new free
output, subtracting the particular solution corresponding to the new origin. -/
noncomputable section
namespace Joint.Chain
open Polynomial
open scoped BigOperators

def freeShift (t : ℂ) (p : Polynomial ℂ) : Polynomial ℂ := p.comp (X + C t)

def held (n : ℕ) (k u t : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  freeShift t p + C (k * u) * ((X + C t)^n - X^n)

def phaseOutput (n : ℕ) (k u t : ℂ) (p : Polynomial ℂ) : ℂ :=
  p.eval t + k*u*t^n

theorem freeShift_comp (s t : ℂ) (p : Polynomial ℂ) :
    freeShift s (freeShift t p) = freeShift (s+t) p := by
  simp only [freeShift, comp_assoc, add_comp, X_comp, C_comp, map_add, add_assoc]

theorem held_comp (n : ℕ) (k u s t : ℂ) (p : Polynomial ℂ) :
    held n k u s (held n k u t p) = held n k u (s+t) p := by
  simp only [held, freeShift, add_comp, comp_assoc, X_comp, C_comp, mul_comp, sub_comp,
    pow_comp, map_add, add_assoc]
  ring

theorem held_many_ticks (n m : ℕ) (k u h : ℂ) (p : Polynomial ℂ) :
    (held n k u h)^[m] p = held n k u ((m:ℂ)*h) p := by
  induction m with
  | zero => simp [held, freeShift]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, held_comp, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem held_boundary (n : ℕ) (hn : 0 < n) (k u t : ℂ) (p : Polynomial ℂ) :
    (held n k u t p).eval 0 = phaseOutput n k u t p := by
  simp [held, freeShift, phaseOutput, eval_comp, zero_pow hn.ne']

/-- The state after a unit pulse of one time unit and a subsequent coast of a units. -/
theorem pulse_free_state (n : ℕ) (k a : ℂ) :
    held n k 0 a (held n k 1 1 0) =
      C k * ((X+C (a+1))^n - (X+C a)^n) := by
  simp [held, freeShift, add_comp, mul_comp, sub_comp, pow_comp, add_assoc]

theorem pulse_output_later (n : ℕ) (k a t : ℂ) :
    phaseOutput n k 0 t (held n k 0 a (held n k 1 1 0)) =
      k * ((a+1+t)^n - (a+t)^n) := by
  rw [pulse_free_state]
  simp only [phaseOutput, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, mul_zero,
    zero_mul, add_zero]
  ring_nf

theorem pulse_output_first (n : ℕ) (k t : ℂ) :
    phaseOutput n k 1 t 0 = k*t^n := by simp [phaseOutput]

/-- At each fast tick the model receives the same held command as the plant. -/
def observerTick (n : ℕ) (k u h : ℂ) (L : Polynomial ℂ)
    (x : Polynomial ℂ × Polynomial ℂ) : Polynomial ℂ × Polynomial ℂ :=
  (held n k u h x.1, held n k u h x.2 + C (x.1.eval 0 - x.2.eval 0)*L)

def mismatch (x : Polynomial ℂ × Polynomial ℂ) := x.1-x.2

def errorTick (h : ℂ) (L p : Polynomial ℂ) : Polynomial ℂ :=
  freeShift h p - C (p.eval 0) * L

theorem mismatch_tick (n : ℕ) (k u h : ℂ) (L : Polynomial ℂ)
    (x : Polynomial ℂ × Polynomial ℂ) :
    mismatch (observerTick n k u h L x) = errorTick h L (mismatch x) := by
  simp only [mismatch, observerTick, held, errorTick, freeShift, sub_comp, eval_sub]
  abel

theorem mismatch_frame (n m : ℕ) (k u h : ℂ) (L : Polynomial ℂ)
    (x : Polynomial ℂ × Polynomial ℂ) :
    mismatch ((observerTick n k u h L)^[m] x) = (errorTick h L)^[m] (mismatch x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', mismatch_tick, ih, Function.iterate_succ_apply']

theorem mismatch_unforced_frame (n m : ℕ) (k u h : ℂ)
    (x : Polynomial ℂ × Polynomial ℂ) :
    mismatch ((observerTick n k u h 0)^[m] x) = freeShift ((m:ℂ)*h) (mismatch x) := by
  rw [mismatch_frame]
  induction m with
  | zero => simp [freeShift]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [errorTick, mul_zero, sub_zero, freeShift_comp, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]

/-- The direct backward-Euler term is solved before the held command is applied. -/
def slowCommand (β γ c b model : ℂ) : ℂ := β * (c+b-2*model)/(1+2*β*γ)

theorem slowCommand_unique {β γ c b model u : ℂ} (h : 1+2*β*γ ≠ 0) :
    u = β*(c+b-2*(model+γ*u)) ↔ u = slowCommand β γ c b model := by
  unfold slowCommand
  rw [eq_div_iff h]
  constructor <;> intro he <;> linear_combination he

end Joint.Chain
end
end CombinedSource60

/-! Source module Joint.ModelOutput -/
section CombinedSource61
/-! An explicit backward-Euler output row on the physical held-chain state.
Time is measured in frame periods. The readout is constructed on polynomials,
so the plant and the model use exactly the same state transition and input. -/
noncomputable section
namespace Joint.Chain
open Polynomial
def target : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => target n * (X+C (n+1 : ℂ))
theorem target_degree (n : ℕ) : (target n).natDegree ≤ n := by
  induction n with
  | zero => simp [target]
  | succ n ih =>
    apply natDegree_mul_le.trans
    rw [natDegree_X_add_C]
    exact Nat.add_le_add_right ih 1
theorem target_at_nat (a n : ℕ) : (target n).eval (a : ℂ) = (((a+1).ascFactorial n : ℕ) : ℂ) := by
  induction n with
  | zero => simp [target]
  | succ n ih => simp [target, ih, Nat.ascFactorial_succ, Nat.cast_add] <;> ring
def outputRow (n : ℕ) (Q p : ℂ[X]) : ℂ :=
  ∑ i ∈ Finset.range (n+1), p.coeff (n-i) * Q.coeff i / (n.choose i : ℂ)
theorem outputRow_translate (n : ℕ) (Q : ℂ[X]) (hQ : Q.natDegree ≤ n) (a : ℂ) :
    outputRow n Q ((X + C a)^n) = Q.eval a := by
  rw [outputRow, eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hc : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [coeff_X_add_C_pow, Nat.sub_sub_self h, Nat.choose_symm h]
  field_simp <;> ring
theorem outputRow_scaled_sub (n : ℕ) (Q p r : ℂ[X]) (k : ℂ) :
    outputRow n Q (C k*(p-r))=k*(outputRow n Q p-outputRow n Q r) := by
  unfold outputRow
  rw [mul_sub k (∑ i ∈ _, _) (∑ i ∈ _, _), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul, coeff_sub]; ring
def modelReadout (n : ℕ) (p : ℂ[X]) := outputRow n (target n) p
/-- The strictly proper Markov coefficients of the readout are differences
of the BE step samples. The model also has direct feedthrough gamma. -/
theorem model_pulse (n a : ℕ) (γ : ℂ) :
    modelReadout n (held n (γ/(n.factorial:ℂ)) 0 a (held n (γ/(n.factorial:ℂ)) 1 1 0)) =
    γ * (((a+1+n).choose n : ℂ) - ((a+n).choose n : ℂ)) := by
  rw [modelReadout, pulse_free_state, outputRow_scaled_sub,
    outputRow_translate n _ (target_degree n), outputRow_translate n _ (target_degree n),
    ← Nat.cast_succ, target_at_nat, target_at_nat,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [hf] <;> ring
theorem model_pulse_BE (n a : ℕ) (γ : ℂ) :
    modelReadout (n+1) (held (n+1) (γ/((n+1).factorial:ℂ)) 0 a
      (held (n+1) (γ/((n+1).factorial:ℂ)) 1 1 0)) =
      γ * ((a+(n+1)).choose n : ℂ) := by
  rw [model_pulse, show a+1+(n+1)=a+(n+1)+1 by omega, Nat.choose_succ_succ]
  push_cast
  ring
theorem modelReadout_add (n : ℕ) (p r : ℂ[X]) :
    modelReadout n (p+r)=modelReadout n p+modelReadout n r := by
  simp only [modelReadout, outputRow, coeff_add, add_mul, add_div, Finset.sum_add_distrib]
theorem modelReadout_sub (n : ℕ) (p r : ℂ[X]) :
    modelReadout n (p-r)=modelReadout n p-modelReadout n r := by
  simp only [modelReadout, outputRow, coeff_sub, sub_mul, sub_div, Finset.sum_sub_distrib]
theorem modelReadout_C_mul (n : ℕ) (u : ℂ) (p : ℂ[X]) :
    modelReadout n (C u * p)=u*modelReadout n p := by
  simp only [modelReadout, outputRow, coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring
theorem target_top (n : ℕ) : (target n).coeff n=1 := by
  induction n with
  | zero => simp [target]
  | succ n ih =>
    rw [target, mul_add, coeff_add, coeff_mul_X, coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (target_degree n)), ih]
    ring
theorem modelReadout_C (n : ℕ) (u : ℂ) : modelReadout n (C u)=u := by
  unfold modelReadout outputRow
  rw [Finset.sum_eq_single n]
  · simp [target_top]
  · intro i hi hin
    have h : n-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [coeff_C, h, Ne.symm h]
  · simp
def modelOrbit (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (n+1), C ((target n).coeff i/(n.choose i : ℂ)) * hasseDeriv (n-i) p
theorem modelOrbit_eval (n : ℕ) (p : ℂ[X]) (a : ℂ) :
    (modelOrbit n p).eval a = modelReadout n (freeShift a p) := by
  simp only [modelOrbit, modelReadout, outputRow, freeShift, ← taylor_apply, taylor_coeff,
    eval_finset_sum, eval_mul, eval_C]
  apply Finset.sum_congr rfl; intro i _; ring
theorem modelOrbit_degree (n : ℕ) (p : ℂ[X]) :
    (modelOrbit n p).natDegree ≤ p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans ((natDegree_hasseDeriv_le ..).trans (Nat.sub_le ..))
theorem modelReadout_shift_polynomial {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    ∃ F : ℂ[X], F.natDegree ≤ n ∧ ∀ a : ℂ, F.eval a=modelReadout n (freeShift a p) :=
  ⟨modelOrbit n p, (modelOrbit_degree n p).trans hp, modelOrbit_eval n p⟩
end Joint.Chain
end
end CombinedSource61

/-! Source module Joint.ChainEliminate -/
section CombinedSource62

/-! Elimination of the held state of a single exponential mode by an exact
power-series identity. The denominator is cleared before evaluating at the
reciprocal eigenvalue, so this also treats modes on the unit circle. -/
noncomputable section
namespace Joint.Chain
open Polynomial
local notation "PS" => PowerSeries ℂ
local notation "x" => (PowerSeries.X : PS)
local notation "c" => PowerSeries.C (R := ℂ)

theorem mode_series_eliminate {F W : ℕ → ℂ} {n : ℕ} {N g : Polynomial ℂ} {z v : ℂ}
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hF : (1-x)^(n+1)*PowerSeries.mk F=(g:PS))
    (hW : (1-x)^(n+1)*PowerSeries.mk W=(N:PS))
    (hstep : ∀ a, F (a+1) = z*F a - v*(z-1)*W a) :
    (1-z⁻¹)^n * F 0 = v * N.eval z⁻¹ := by
  have he : (1-c z*x)*PowerSeries.mk F =
      c (F 0) - c (v*(z-1))*(x*PowerSeries.mk W) := by
    rw [sub_mul, one_mul, mul_assoc]
    ext a
    cases a with
    | zero => simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    | succ a =>
      simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_sub]
      rw [hstep]; ring
  have hps : (1-c z*x)*(g:PS) =
      (1-x)^(n+1)*c (F 0) - c (v*(z-1))*x*(N:PS) := by
    rw [← hF, ← hW]
    linear_combination (1-x)^(n+1)*he
  have hpoly : (1-C z*X)*g = (1-X)^(n+1)*C (F 0) - C (v*(z-1))*X*N := by
    apply Polynomial.coe_injective ℂ
    change (((1-C z*X)*g : Polynomial ℂ) : PS) = (((1-X)^(n+1)*C (F 0) - C (v*(z-1))*X*N : Polynomial ℂ) : PS)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_pow] using hps
  have hp := congrArg (fun p : Polynomial ℂ => p.eval z⁻¹) hpoly
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, mul_inv_cancel₀ hz,
    sub_self, zero_mul] at hp
  have ha : (z-1)*z⁻¹ = 1-z⁻¹ := by field_simp
  have hne : 1-z⁻¹ ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    exact hz1 (inv_eq_one.mp this.symm)
  apply (mul_left_cancel₀ hne)
  rw [pow_succ, show v*(z-1)*z⁻¹ = v*(1-z⁻¹) by rw [mul_assoc, ha]] at hp
  linear_combination -hp

theorem target_step_series (n : ℕ) :
    (1-x)^(n+1)*PowerSeries.mk (fun a : ℕ => (target n).eval (a:ℂ)) =
      ((C (n.factorial:ℂ) : Polynomial ℂ) : PS) := by
  have he : PowerSeries.mk (fun a : ℕ => (target n).eval (a:ℂ)) =
      c (n.factorial:ℂ)*PowerSeries.mk (fun a : ℕ => ((n+a).choose n : ℂ)) := by
    ext a
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, target_at_nat,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.add_comm a n]
  rw [he, Polynomial.coe_C]
  calc
    _ = c (n.factorial:ℂ) *
      (PowerSeries.mk (fun a : ℕ => ((n+a).choose n : ℂ))*((1-x)^(n+1))) := by ring
    _ = _ := by rw [PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

def forcedFree (n : ℕ) (k u : ℂ) (p : Polynomial ℂ) := p + C (k*u)*X^n

theorem forcedFree_degree {n : ℕ} (k u : ℂ) (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    (forcedFree n k u p).natDegree ≤ n := by
  apply (natDegree_add_le ..).trans
  apply max_le hp
  exact (natDegree_C_mul_le ..).trans (by simp)

theorem forcedFree_step {n : ℕ} {k u z : ℂ} {p : Polynomial ℂ}
    (hplant : C z*p = held n k u 1 p) :
    freeShift 1 (forcedFree n k u p) =
      C z * forcedFree n k u p - C (k*u*(z-1))*X^n := by
  simp only [held, freeShift, forcedFree, add_comp, mul_comp, C_comp, pow_comp, X_comp] at *
  simp only [map_mul, map_sub, map_one] at *
  linear_combination -hplant

theorem shift_fixed_constant {p : Polynomial ℂ} (h : freeShift 1 p = p) :
    p = C (p.eval 0) := by
  have hn : ∀ a : ℕ, p.eval (a:ℂ) = p.eval 0 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have he := congrArg (fun f : Polynomial ℂ => f.eval (a:ℂ)) h
      simpa only [freeShift, eval_comp, eval_add, eval_X, eval_C, Nat.cast_succ, ih] using he
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨a,rfl⟩
  simpa using hn a

theorem shift_eigen_zero {p : Polynomial ℂ} {z : ℂ} (hz : z ≠ 1)
    (he : C z * p = freeShift 1 p) : p = 0 := by
  have hl := congrArg leadingCoeff he
  simp only [leadingCoeff_mul, leadingCoeff_C, freeShift,
    leadingCoeff_comp (p:=p) (by rw [natDegree_X_add_C]; decide : (X + C (1:ℂ)).natDegree ≠ 0),
    leadingCoeff_X_add_C, one_pow, mul_one] at hl
  have hp : (z-1)*p.leadingCoeff=0 := by linear_combination hl
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hz))

end Joint.Chain
end
end CombinedSource62

/-! Source module Joint.PhaseSeries -/
section CombinedSource63

namespace Joint.Phase

noncomputable section

local notation "PS" => PowerSeries ℝ
local notation "x" => (PowerSeries.X : PS)
local notation "c" => PowerSeries.C (R := ℝ)
local notation "∂X" => PowerSeries.derivative ℝ

/-- Coefficients are the exact step response in slow-time units, divided by the gain. -/
def stepSeries (n : ℕ) (θ : ℝ) : PS :=
  PowerSeries.mk fun a => ((a:ℝ)+θ)^n / (n.factorial:ℝ)

theorem stepSeries_succ (n : ℕ) (θ : ℝ) :
    stepSeries (n+1) θ = c ((n:ℝ)+1)⁻¹ * (x * ∂X (stepSeries n θ) + c θ * stepSeries n θ) := by
  ext a
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul]
  cases a with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp only [stepSeries, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ, div_eq_mul_inv, mul_inv_rev]
    ring
  | succ a =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [stepSeries, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem transport_derivative (n : ℕ) (θ : ℝ) (F : PS) :
    (1-x)^(n+2) * (x * ∂X F + c θ * F) =
      x * ∂X ((1-x)^(n+1)*F) + c θ * ((1-x)^(n+1)*F) +
      x * (c ((n:ℝ)+1-θ) * ((1-x)^(n+1)*F) - x * ∂X ((1-x)^(n+1)*F)) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    PowerSeries.derivative_X, zero_sub, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
    map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  simp only [pow_succ]
  ring

/-- Formal-series identity for the shifted Euler–Frobenius numerator. -/
theorem shifted_generating (n : ℕ) (θ : ℝ) :
    (1-x)^(n+1) * stepSeries n θ = (numerator n θ : PS) := by
  induction n with
  | zero =>
    ext a
    simp only [numerator, Polynomial.coe_one, zero_add, pow_one, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_one]
    cases a with
    | zero => simp [stepSeries, PowerSeries.coeff_zero_X_mul]
    | succ a => simp [stepSeries, PowerSeries.coeff_succ_X_mul]
  | succ n ih =>
    rw [stepSeries_succ, numerator]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_C,
      Polynomial.coe_X, ← PowerSeries.derivative_coe, ← ih]
    calc
      _ = c ((n:ℝ)+1)⁻¹ * ((1-x)^(n+2) * (x * ∂X (stepSeries n θ) + c θ * stepSeries n θ)) := by ring
      _ = _ := by rw [transport_derivative]

/-- A unit pulse held for one complete frame is the first difference of two steps. -/
def heldSeries (n : ℕ) (θ γ : ℝ) : PS := c γ * ((1-x) * stepSeries n θ)

theorem held_coeff (n : ℕ) (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (γ : ℝ) (a : ℕ) :
    PowerSeries.coeff (R := ℝ) a (heldSeries n θ γ) = γ / (n.factorial : ℝ) *
      (((a:ℝ)+θ)^n - (max ((a:ℝ)+θ-1) 0)^n) := by
  unfold heldSeries
  rw [PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
  cases a with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp only [stepSeries, PowerSeries.coeff_mk, Nat.cast_zero, zero_add,
      max_eq_right (by linarith : θ-1 ≤ 0), zero_pow (Nat.ne_of_gt hn), sub_zero]
    ring
  | succ a =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [stepSeries, PowerSeries.coeff_mk, Nat.cast_succ]
    have heq : (a:ℝ)+1+θ-1 = (a:ℝ)+θ := by ring
    rw [heq, max_eq_left (by positivity)]
    ring

theorem held_transfer (n : ℕ) (θ γ : ℝ) :
    (1-x)^n * heldSeries n θ γ = c γ * (numerator n θ : PS) := by
  unfold heldSeries
  rw [← shifted_generating]
  ring

end
end Joint.Phase
end CombinedSource63

/-! Source module Joint.PhaseAnalytic -/
section CombinedSource64

namespace Joint.Phase

noncomputable section
local notation "PS" => PowerSeries ℝ
local notation "x" => (PowerSeries.X : PS)

/-- Convergent evaluation of a real formal series at a complex delay variable. -/
def HasEval (F : PS) (s v : ℂ) : Prop :=
  HasSum (fun a : ℕ => (PowerSeries.coeff (R := ℝ) a F : ℂ) * s^a) v

private theorem eval_diff {F : PS} {s v : ℂ} (h : HasEval F s v) :
    HasEval ((1-x)*F) s ((1-s)*v) := by
  have hX : HasEval (x*F) s (v*s) := by
    unfold HasEval
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, PowerSeries.coeff_zero_X_mul, Complex.ofReal_zero,
      zero_mul, sub_zero, PowerSeries.coeff_succ_X_mul, pow_succ]
    exact (h.mul_right s).congr_fun fun a => by ring
  rw [sub_mul, one_mul]
  have he : (1-s)*v = v-v*s := by ring
  rw [he]
  exact (h.sub hX).congr_fun fun a => by simp [sub_mul]

private theorem eval_diff_pow {F : PS} {s v : ℂ} (h : HasEval F s v) (k : ℕ) :
    HasEval ((1-x)^k*F) s ((1-s)^k*v) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [pow_succ', mul_assoc] using eval_diff ih

private theorem polynomial_eval (p : Polynomial ℝ) (s : ℂ) :
    HasEval (p : PS) s (p.eval₂ (algebraMap ℝ ℂ) s) := by
  unfold HasEval
  simp only [Polynomial.coeff_coe, Polynomial.eval₂_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun a ha => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using ha)]
    simp

private theorem step_summable (n : ℕ) (θ : ℝ) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun a : ℕ => (PowerSeries.coeff (R := ℝ) a (stepSeries n θ) : ℂ) * s^a := by
  have h : Summable fun a : ℕ => ((a:ℂ)+(θ:ℂ))^n*s^a := by
    simp only [add_pow, Finset.sum_mul]
    apply summable_sum
    intro i _
    exact ((summable_pow_mul_geometric_of_norm_lt_one i hs).mul_right
      ((θ:ℂ)^(n-i)*(n.choose i : ℂ))).congr fun a => by ring
  exact (h.div_const (n.factorial:ℂ)).congr fun a => by
    simp [stepSeries, div_eq_mul_inv]; ring

/-- The series in the paper converges at every complex point of the open disk. -/
theorem analytic_generating (n : ℕ) (θ : ℝ) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun a : ℕ => ((a:ℂ)+(θ:ℂ))^n / (n.factorial:ℂ) * s^a)
      (atPhase n θ s / (1-s)^(n+1)) := by
  have h := (step_summable n θ hs).hasSum
  let v : ℂ := ∑' a : ℕ, (PowerSeries.coeff (R := ℝ) a (stepSeries n θ) : ℂ) * s^a
  have hF : HasEval (stepSeries n θ) s v := h
  have hG := eval_diff_pow hF (n+1)
  rw [shifted_generating] at hG
  have he := hG.unique (polynomial_eval (numerator n θ) s)
  have hs' : 1-s ≠ 0 := by intro hh; have := sub_eq_zero.mp hh; rw [← this] at hs; norm_num at hs
  have hv : v = atPhase n θ s / (1-s)^(n+1) := by
    rw [eq_div_iff (pow_ne_zero _ hs'), mul_comm]; exact he
  rw [← hv]
  exact hF.congr_fun fun a => by simp [stepSeries]

/-- The convergent phase transform of the held impulse. -/
theorem analytic_held_transfer (n : ℕ) (θ γ : ℝ) {s : ℂ} (hs : ‖s‖ < 1) :
    HasEval (heldSeries n θ γ) s ((γ:ℂ)*atPhase n θ s/(1-s)^n) := by
  have h : HasEval (stepSeries n θ) s (atPhase n θ s / (1-s)^(n+1)) :=
    (analytic_generating n θ hs).congr_fun fun a => by simp [stepSeries]
  have hD := eval_diff h
  have hs' : 1-s ≠ 0 := by intro hh; have := sub_eq_zero.mp hh; rw [← this] at hs; norm_num at hs
  have he : (γ:ℂ)*atPhase n θ s/(1-s)^n =
      (γ:ℂ)*((1-s)*(atPhase n θ s/(1-s)^(n+1))) := by
    rw [pow_succ]; field_simp
  rw [he]
  exact (hD.mul_left (γ:ℂ)).congr_fun fun a => by simp [heldSeries, PowerSeries.coeff_C_mul, mul_assoc]

/-- The physical state is forced for the first frame and coasts thereafter. -/
def physicalPulse (n : ℕ) (θ γ : ℝ) : ℕ → ℂ
  | 0 => Joint.Chain.phaseOutput n ((γ:ℂ)/(n.factorial:ℂ)) 1 θ 0
  | a+1 => Joint.Chain.phaseOutput n ((γ:ℂ)/(n.factorial:ℂ)) 0 θ
      (Joint.Chain.held n ((γ:ℂ)/(n.factorial:ℂ)) 0 a (Joint.Chain.held n ((γ:ℂ)/(n.factorial:ℂ)) 1 1 0))

theorem physicalPulse_eq_coeff (n : ℕ) (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (γ : ℝ) (a : ℕ) : physicalPulse n θ γ a = (PowerSeries.coeff (R := ℝ) a (heldSeries n θ γ) : ℂ) := by
  rw [held_coeff n hn hθ hθ']
  cases a with
  | zero =>
    simp [physicalPulse, Joint.Chain.pulse_output_first, max_eq_right (by linarith : θ-1 ≤ 0), zero_pow hn.ne']
  | succ a =>
    simp only [physicalPulse, Joint.Chain.pulse_output_later, Nat.cast_succ]
    have he : (a:ℝ)+1+θ-1 = (a:ℝ)+θ := by ring
    rw [he, max_eq_left (by positivity)]
    push_cast
    ring

theorem physicalPulse_transform (n : ℕ) (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (γ : ℝ) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun a : ℕ => physicalPulse n θ γ a * s^a) ((γ:ℂ)*atPhase n θ s/(1-s)^n) :=
  (analytic_held_transfer n θ γ hs).congr_fun fun a => by rw [physicalPulse_eq_coeff n hn hθ hθ']

theorem complex_step_numerator (i : ℕ) (θ : ℝ) :
    (1-PowerSeries.X : PowerSeries ℂ)^(i+1) * PowerSeries.mk (fun a : ℕ => ((a:ℂ)+(θ:ℂ))^i) =
      ((Polynomial.C (i.factorial:ℂ) * (numerator i θ).map (algebraMap ℝ ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
  have he := congrArg (PowerSeries.map Complex.ofRealHom) (shifted_generating i θ)
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X] at he
  have hF : PowerSeries.mk (fun a : ℕ => ((a:ℂ)+(θ:ℂ))^i) = PowerSeries.C (R := ℂ) (i.factorial:ℂ) *
      PowerSeries.map Complex.ofRealHom (stepSeries i θ) := by
    ext a
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    have hne : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    simp [stepSeries]; field_simp [hne]
  change _ = ((Polynomial.C (i.factorial:ℂ) * (numerator i θ).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ)
  rw [hF, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.polynomial_map_coe, ← he]
  ring

/-- Polynomial-in-time data have a generating series with denominator (1-X)^(n+1). -/
theorem complex_polynomial_sample_series (f : Polynomial ℂ) (n : ℕ) (hn : f.natDegree ≤ n) :
    ∃ g : Polynomial ℂ, (1-PowerSeries.X : PowerSeries ℂ)^(n+1) *
      PowerSeries.mk (fun a : ℕ => f.eval (a:ℂ)) = (g : PowerSeries ℂ) := by
  let mono (i : ℕ) : PowerSeries ℂ := PowerSeries.mk fun a : ℕ => (a:ℂ)^i
  have hsum : PowerSeries.mk (fun a : ℕ => f.eval (a:ℂ)) =
      ∑ i ∈ Finset.range (n+1), PowerSeries.C (R := ℂ) (f.coeff i) * mono i := by
    ext a
    simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul, mono]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn) _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_induction _ (fun F : PowerSeries ℂ => ∃ g : Polynomial ℂ, F = (g : PowerSeries ℂ))
  · rintro a b ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p+q, by simp [hp,hq]⟩
  · exact ⟨0, by simp⟩
  · intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let p : Polynomial ℂ := Polynomial.C (i.factorial:ℂ) * (numerator i 0).map (algebraMap ℝ ℂ)
    have hp : (1-PowerSeries.X : PowerSeries ℂ)^(i+1) * PowerSeries.mk (fun a : ℕ => (a:ℂ)^i) = (p : PowerSeries ℂ) := by
      simpa only [Complex.ofReal_zero, add_zero, p] using complex_step_numerator i 0
    refine ⟨Polynomial.C (f.coeff i) * (1-Polynomial.X)^(n-i) * p, ?_⟩
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, ← hp, mono]
    have he : n+1 = (n-i)+(i+1) := by omega
    conv_lhs => rw [he, pow_add]
    ring

end
end Joint.Phase
end CombinedSource64

/-! Source module Joint.ChainModes -/
section CombinedSource65

/-! Spectral elimination in the actual free-output polynomial coordinates.
The exceptional eigenvalue 1 is treated directly from the physical and
controller equations. All other candidate modes yield the exact shifted
phase transfer before the strict gain bound is applied. -/
noncomputable section
namespace Joint.Chain
open Polynomial

theorem physical_mode_output {n : ℕ} (θ : ℝ) {γ u z : ℂ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ n) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hplant : C z*p = held n (γ/(n.factorial:ℂ)) u 1 p) :
    (1-z⁻¹)^n * phaseOutput n (γ/(n.factorial:ℂ)) u θ p =
      γ*u*Phase.atPhase n θ z⁻¹ := by
  let k := γ/(n.factorial:ℂ)
  let f := forcedFree n k u p
  let F := freeShift (θ:ℂ) f
  have hd : F.natDegree ≤ n := by
    change (taylor (θ:ℂ) f).natDegree ≤ n
    rw [natDegree_taylor]; exact forcedFree_degree _ _ _ hp
  obtain ⟨g,hg⟩ := Phase.complex_polynomial_sample_series F n hd
  have he := forcedFree_step hplant
  have hstep (a : ℕ) : F.eval ((a+1:ℕ):ℂ) =
      z*F.eval (a:ℂ)-(k*u)*(z-1)*((a:ℂ)+(θ:ℂ))^n := by
    have hh := congrArg (fun r : Polynomial ℂ => r.eval ((a:ℂ)+(θ:ℂ))) he
    simp only [freeShift, eval_comp, eval_add, eval_X, eval_C, eval_sub, eval_mul, eval_pow] at hh
    simp only [F, f, freeShift, eval_comp, eval_add, eval_X, eval_C, Nat.cast_succ, k]
    convert hh using 2; ring
  have hm := mode_series_eliminate hz hz1 hg (Phase.complex_step_numerator n θ) hstep
  simp only [F, f, freeShift, forcedFree, eval_comp, eval_add, eval_C, eval_X, eval_mul,
    eval_pow, eval_map, Nat.cast_zero, zero_add] at hm
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  change (1-z⁻¹)^n*(p.eval (θ:ℂ)+k*u*(θ:ℂ)^n) = _
  rw [hm]
  unfold Phase.atPhase k
  field_simp [hf] <;> ring

theorem model_mode_output {n : ℕ} {γ u z : ℂ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ n) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hplant : C z*p = held n (γ/(n.factorial:ℂ)) u 1 p) :
    (1-z⁻¹)^n * (modelReadout n p+γ*u) = γ*u := by
  let k := γ/(n.factorial:ℂ)
  let f := forcedFree n k u p
  obtain ⟨F, hF, hFe⟩ := modelReadout_shift_polynomial f (forcedFree_degree _ _ _ hp)
  obtain ⟨g,hg⟩ := Phase.complex_polynomial_sample_series F n hF
  have he : freeShift 1 f = C z * f - C (k*u*(z-1))*X^n := forcedFree_step hplant
  have hstep (a : ℕ) : F.eval ((a+1:ℕ):ℂ) =
      z*F.eval (a:ℂ)-(k*u)*(z-1)*(target n).eval (a:ℂ) := by
    rw [hFe, hFe, Nat.cast_succ, ← freeShift_comp, he]
    simp only [freeShift, sub_comp, mul_comp, C_comp, pow_comp, X_comp, modelReadout_sub,
      modelReadout_C_mul]
    simp only [modelReadout, outputRow_translate n _ (target_degree n)]
  have hm := mode_series_eliminate hz hz1 hg (target_step_series n) hstep
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have ht : modelReadout n (X^n) = (n.factorial:ℂ) := by
    have hh := outputRow_translate n (target n) (target_degree n) 0
    rw [← Nat.cast_zero, target_at_nat] at hh
    simpa [modelReadout, Nat.ascFactorial_eq_factorial_mul_choose] using hh
  simp only [hFe, Nat.cast_zero, freeShift, C_0, add_zero, comp_X, f, forcedFree,
    modelReadout_add, modelReadout_C_mul, ht, eval_C] at hm
  have hk : k*u*(n.factorial:ℂ)=γ*u := by dsimp [k]; field_simp
  simpa only [hk] using hm

theorem chain_mode_zero {n ν : ℕ} (hn : 0 < n) {β γ θ : ℝ} (hβ : 0 < β)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < β*γ)
    {z u c y : ℂ} {p : Polynomial ℂ} (hz : 1 ≤ ‖z‖) (hp : p.natDegree < n)
    (hplant : C z*p = held n ((γ:ℂ)/n.factorial) u 1 p)
    (hstate : z*c=u/(β:ℂ))
    (hcontroller : u=(β:ℂ)*(c+y-2*(modelReadout n p+(γ:ℂ)*u)))
    (hdelay : z^ν*y=phaseOutput n ((γ:ℂ)/n.factorial) u θ p) :
    p=0 ∧ c=0 ∧ u=0 ∧ y=0 := by
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have hb : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hgR : 0 < γ := pos_of_mul_pos_right (lt_trans (by positivity) hq) hβ.le
  have hg : (γ:ℂ) ≠ 0 := by exact_mod_cast hgR.ne'
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  by_cases hz1 : z=1
  · subst z
    let k := (γ:ℂ)/(n.factorial:ℂ)
    have hfixed : freeShift 1 (forcedFree n k u p)=forcedFree n k u p := by
      simpa only [C_1, one_mul, sub_self, mul_zero, C_0, zero_mul, sub_zero, k]
        using forcedFree_step hplant
    have hconst := shift_fixed_constant hfixed
    have hc := congrArg (fun f : Polynomial ℂ => f.coeff n) hconst
    simp only [forcedFree, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
      coeff_eq_zero_of_natDegree_lt hp, zero_add, coeff_C, if_neg hn.ne'] at hc
    have hu : u=0 := (mul_eq_zero.mp hc).resolve_left (div_ne_zero hg hf)
    subst u
    have hpc : p=C (p.eval 0) := by simpa [forcedFree] using hconst
    have hy : y=p.eval 0 := by
      simpa only [one_pow, one_mul, phaseOutput, mul_zero, zero_mul, add_zero,
        show p.eval (θ:ℂ)=p.eval 0 by conv_lhs => rw [hpc, eval_C]] using hdelay
    have hM : modelReadout n p = p.eval 0 := by conv_lhs => rw [hpc, modelReadout_C]
    have hc0 : c=0 := by simpa using hstate
    rw [hc0, hM, hy] at hcontroller
    have hy0 : p.eval 0=0 := by
      exact (mul_eq_zero.mp (show (β:ℂ)*p.eval 0=0 by linear_combination hcontroller)).resolve_left hb
    exact ⟨by simpa [hy0] using hpc, hc0, rfl, hy.trans hy0⟩
  · set s := z⁻¹
    set a := (1-s)^n
    set M := modelReadout n p + (γ:ℂ)*u
    have hM : a*M=(γ:ℂ)*u := model_mode_output hp.le hz0 hz1 hplant
    have hY : a*(z^ν*y)=(γ:ℂ)*u*Phase.atPhase n θ s := by
      rw [hdelay]; exact physical_mode_output θ hp.le hz0 hz1 hplant
    have hctrl : (1-s)*u=(β:ℂ)*(y-2*M) := by
      have hh : (β:ℂ)*c=s*u := by dsimp [s]; field_simp [hb,hz0] at hstate ⊢; linear_combination hstate
      linear_combination hcontroller + hh
    have hh : Phase.den n (β*γ) s * u = (β:ℂ)*(a*y) := by
      simp only [Phase.den, Complex.ofReal_mul, pow_succ]
      change (a*(1-s)+2*((β:ℂ)*γ))*u = _
      linear_combination a*hctrl - 2*(β:ℂ)*hM
    have hfinal : (z^ν*Phase.den n (β*γ) s - ((β*γ:ℝ):ℂ)*Phase.atPhase n θ s)*u=0 := by
      rw [Complex.ofReal_mul]
      linear_combination z^ν*hh + (β:ℂ)*hY
    have hs : ‖s‖≤1 := by rw [show s=z⁻¹ by rfl, norm_inv]; exact inv_le_one_of_one_le₀ hz
    have hsep := Phase.scaled_phase_lt_den hθ hθ' hq hs
    have hmem : ‖Phase.den n (β*γ) s‖ ≤ ‖z^ν * Phase.den n (β*γ) s‖ := by
      rw [norm_mul, norm_pow]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
    have hne : z^ν*Phase.den n (β*γ) s-((β*γ:ℝ):ℂ)*Phase.atPhase n θ s ≠ 0 := by
      intro he; rw [sub_eq_zero.mp he] at hmem; exact (not_lt_of_ge hmem) hsep
    have hu : u=0 := (mul_eq_zero.mp hfinal).resolve_left hne
    have hp0 := shift_eigen_zero hz1 (show C z*p=freeShift 1 p by simpa [held, hu] using hplant)
    have hc0 : c=0 := (mul_eq_zero.mp (show z*c=0 by simpa [hu] using hstate)).resolve_left hz0
    have hy0 : y=0 := (mul_eq_zero.mp (show z^ν*y=0 by simpa [phaseOutput,hp0,hu] using hdelay)).resolve_left (pow_ne_zero _ hz0)
    exact ⟨hp0,hc0,hu,hy0⟩

end Joint.Chain
end
end CombinedSource65

/-! Source module Joint.ChainLimits -/
section CombinedSource66
/-! Quantitative slow poles for each sampling phase. -/
noncomputable section
namespace Joint.Chain
open Polynomial Article15 Filter
open scoped Topology
theorem phase_top (n : ℕ) (θ : ℝ) :
    (Phase.numerator n θ).coeff n=(1-θ)^n/(n.factorial:ℝ) := by
  induction n with
  | zero => simp [Phase.numerator]
  | succ n ih =>
    rw [Phase.coeff_succ_succ, Phase.coeff_above n θ (n+1) (by omega), ih, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hs : (n:ℝ)+1≠0 := by positivity
    field_simp; ring
def normalizer (q : ℝ) : ℂ := (1+2*(q:ℂ))⁻¹
def openMonic (n : ℕ) (q : ℝ) : ℂ[X] := C (normalizer q) * (Phase.zDen n q).map (algebraMap ℝ ℂ)
def factoredNum (n : ℕ) (q θ : ℝ) : ℂ[X] :=
  C (normalizer q * (q:ℂ))*(Phase.zNumerator n θ).map (algebraMap ℝ ℂ)
theorem zNum_degree (n : ℕ) (θ : ℝ) : (Phase.zNumerator n θ).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simpa [Phase.zNumerator,coeff_reflect,revAt,not_le_of_gt hi] using Phase.coeff_above n θ i hi
theorem openMonic_degree_le (n : ℕ) (q : ℝ) : (openMonic n q).natDegree ≤ n+1 := by
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_map_le.trans
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_pow, ← C_1, natDegree_X_sub_C]; simp
  · exact (natDegree_C_mul_le ..).trans (by simp)
theorem openMonic_top (n : ℕ) {q : ℝ} (hq : 0<q) : (openMonic n q).coeff (n+1)=1 := by
  have hh : ((X-1:ℝ[X])^(n+1)).coeff (n+1)=1 := by
    have hd : ((X-1:ℝ[X])^(n+1)).natDegree = n+1 := by rw [natDegree_pow, ← C_1, natDegree_X_sub_C]; simp
    have he := ((monic_X_sub_C (1:ℝ)).pow (n+1)).coeff_natDegree
    simpa only [C_1,hd] using he
  have hr : (1:ℝ)+2*q≠0 := by positivity
  have hc : (1:ℂ)+2*(q:ℂ)≠0 := by exact_mod_cast hr
  rw [openMonic,coeff_C_mul,coeff_map,Phase.zDen,coeff_add,hh,coeff_C_mul,coeff_X_pow_self]
  simp [normalizer,hc]
theorem openMonic_degree (n : ℕ) {q : ℝ} (hq : 0<q) : (openMonic n q).natDegree=n+1 :=
  le_antisymm (openMonic_degree_le ..) (le_natDegree_of_ne_zero (by rw [openMonic_top n hq]; exact one_ne_zero))
theorem openMonic_monic (n : ℕ) {q : ℝ} (hq : 0<q) : (openMonic n q).Monic := by
  rw [Monic, leadingCoeff, openMonic_degree n hq, openMonic_top n hq]
theorem factored_const (n : ℕ) (q θ : ℝ) :
    (factoredNum n q θ).coeff 0 =
      ((q*(1-θ)^n/((1+2*q)*n.factorial):ℝ):ℂ) := by
  simp [factoredNum, normalizer, coeff_C_mul, coeff_map, Phase.zNumerator, coeff_reflect,
    revAt_zero, phase_top, mul_inv_rev, div_eq_mul_inv]; ring
theorem factored_degree (n : ℕ) (q θ : ℝ) : (factoredNum n q θ).natDegree≤n :=
  (natDegree_C_mul_le ..).trans (natDegree_map_le.trans (zNum_degree n θ))
def normalizedClosed (n ν : ℕ) (q θ : ℝ) : ℂ[X] := C (normalizer q)*chainClosed n ν θ q
theorem normalized_identity (n ν : ℕ) (q θ : ℝ) :
    closurePolynomial (openMonic n q) (X^1 * factoredNum n q θ) ν=normalizedClosed n ν q θ := by
  simp only [closurePolynomial, openMonic, factoredNum,normalizedClosed,chainClosed,
    map_mul,pow_one]; ring
theorem phase_slow_bound (n ν : ℕ) {q θ : ℝ} (hq : 0<q) (ht : θ≤1) (hd : 1<ν) :
    (q*(1-θ)^n/((1+2*q)*n.factorial))^(((n+ν:ℕ):ℝ)⁻¹) ≤ rootRadius (normalizedClosed n ν q θ) := by
  have hθ : 0 ≤ 1-θ := sub_nonneg.mpr ht
  have H := shifted_delayed_rootRadius_lower_bound (openMonic_monic n hq) 1 ν hd
    ((factored_degree n q θ).trans (by rw [openMonic_degree n hq]; omega))
  rw [normalized_identity, factored_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (by positivity), openMonic_degree n hq, show n+1+(ν-1)=n+ν by omega] at H
  exact H
theorem phase_slow_limit (n : ℕ) {q θ : ℝ} (hq : (2:ℝ)^(n+1)<q) (ht : 0≤θ) (ht' : θ<1) :
    Tendsto (fun ν => rootRadius (normalizedClosed n ν q θ)) atTop (𝓝 1) := by
  have hq' : 0<q := (by positivity : 0<(2:ℝ)^(n+1)).trans hq
  have hθ : 0 < 1-θ := sub_pos.mpr ht'
  have hconst : 0<q*(1-θ)^n/((1+2*q)*n.factorial) := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (geometric_mean_tendsto_one hconst n) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 1] with ν hν; exact phase_slow_bound n ν hq' ht'.le hν
  · apply Eventually.of_forall; intro ν; apply (rootRadius_lt_one ?_).le
    intro z hz
    have hr : (1:ℝ)+2*q≠0 := by positivity
    have hc : (1:ℂ)+2*(q:ℂ)≠0 := by exact_mod_cast hr
    simp only [normalizedClosed,eval_mul,eval_C,normalizer] at hz
    exact chain_closed_schur ν ht ht'.le hq z ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hc))
end Joint.Chain
end
end CombinedSource66

/-! Source module Joint.ChainDeterminant -/
section CombinedSource67

/-! The scalar factor contributed by closing the held command.  At a regular
frequency of the forced-command realization, its unit-input state satisfies
the original plant, controller-memory, and transport equations. -/
noncomputable section
namespace Joint.Chain
open Polynomial Matrix Article15

theorem command_factor {n ν : ℕ} {β γ θ : ℝ} {z c y : ℂ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ n) (hb : (β:ℂ) ≠ 0) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0)
    (hplant : C z*p = held n ((γ:ℂ)/n.factorial) 1 1 p)
    (hstate : z*c=1/(β:ℂ))
    (hdelay : z^ν*y=phaseOutput n ((γ:ℂ)/n.factorial) 1 θ p) :
    (z-1)^n*z^(ν+1)*(1-slowCommand β γ c y (modelReadout n p)) =
      (normalizedClosed n ν (β*γ) θ).eval z := by
  let s := z⁻¹
  let a := (1-s)^n
  let v := slowCommand β γ c y (modelReadout n p)
  have hc : (β:ℂ)*c=s := by dsimp [s]; field_simp [hz,hb] at hstate ⊢; linear_combination hstate
  have hm : a*(modelReadout n p+(γ:ℂ))=(γ:ℂ) := by
    simpa only [mul_one] using model_mode_output hp hz hz1 hplant
  have hy : a*(z^ν*y)=(γ:ℂ)*Phase.atPhase n θ s := by
    rw [hdelay]
    simpa only [mul_one] using physical_mode_output θ hp hz hz1 hplant
  have hu : (1+2*(β:ℂ)*γ)*v=(β:ℂ)*(c+y-2*modelReadout n p) := by
    dsimp [v,slowCommand]; field_simp
  have hscalar : z^ν*a*(1+2*(β:ℂ)*γ)*(1-v) =
      z^ν*Phase.den n (β*γ) s-((β*γ:ℝ):ℂ)*Phase.atPhase n θ s := by
    simp only [Phase.den, Complex.ofReal_mul, pow_succ]
    change _ = z^ν*(a*(1-s)+2*((β:ℂ)*γ))- _ 
    linear_combination -z^ν*a*hu - z^ν*a*hc + 2*z^ν*(β:ℂ)*hm - (β:ℂ)*hy
  have ha : z^n*a=(z-1)^n := by dsimp [a,s]; rw [← mul_pow]; congr 1; field_simp
  have he : (normalizedClosed n ν (β*γ) θ).eval z =
      ((1+2*(β:ℂ)*γ)⁻¹) * (z^(n+1)*(z^ν*Phase.den n (β*γ) s -
        ((β*γ:ℝ):ℂ)*Phase.atPhase n θ s)) := by
    simp only [normalizedClosed,normalizer,chainClosed,eval_mul,eval_C,eval_sub,eval_pow,
      eval_X,eval_map, Phase.eval_zNumerator n θ hz,Phase.eval_zDen n (β*γ) hz, Complex.ofReal_mul, s,pow_succ]
    ring
  rw [he, ← hscalar, ← ha]
  change _*(1-v)=_
  field_simp [hden]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_one_eval (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (U : Matrix Unit ι ℂ)
    {z : ℂ} (h : A.charpoly.eval z ≠ 0) :
    (A+B*U).charpoly.eval z = A.charpoly.eval z *
      (1 - (U *ᵥ ((z • (1 : Matrix ι ι ℂ)-A)⁻¹ *ᵥ (fun i => B i ()))) ()) := by
  let P := z • (1 : Matrix ι ι ℂ)-A
  have hp : IsUnit P.det := isUnit_iff_ne_zero.mpr (by simpa only [charpoly_eval, P] using h)
  letI := Matrix.invertibleOfIsUnitDet P hp
  have H := feedback_determinant P B (1 : Matrix Unit Unit ℂ) U
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (1-U*P⁻¹*B)] at H
  rw [charpoly_eval,charpoly_eval, show z • 1 - (A+B*U) = P-B*U by dsimp [P]; abel, H]
  rw [Matrix.mulVec_mulVec]
  rfl

theorem forcing_resolvent_state (A : Matrix ι ι ℂ) (b : ι → ℂ) {z : ℂ}
    (h : A.charpoly.eval z ≠ 0) :
    let x := (z • (1 : Matrix ι ι ℂ)-A)⁻¹ *ᵥ b
    z • x = A *ᵥ x + b := by
  let P := z • (1 : Matrix ι ι ℂ)-A
  have hp : IsUnit P.det := isUnit_iff_ne_zero.mpr (by simpa only [charpoly_eval,P] using h)
  have H : P *ᵥ (P⁻¹ *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hp, Matrix.one_mulVec]
  change z • (P⁻¹ *ᵥ b) = A *ᵥ (P⁻¹ *ᵥ b) + b
  conv_lhs at H => lhs; change z • (1 : Matrix ι ι ℂ) - A
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at H
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

end Joint.Chain
end
end CombinedSource67

/-! Source module Joint.TransportFrame -/
section CombinedSource68

/-! The chronological finite frame map on the error and physical plant coefficients,
controller memory and the retained phase samples. -/
namespace Joint.Frame
open Polynomial Matrix
noncomputable section

abbrev Core (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit
abbrev Index (n ν : ℕ) := Core n ⊕ Fin ν
abbrev State (n ν : ℕ) := Index n ν → ℂ

def err {n ν : ℕ} (x : State n ν) (i : Fin n) : ℂ := x (.inl (.inl i))
def plant {n ν : ℕ} (x : State n ν) (i : Fin n) : ℂ := x (.inl (.inr (.inl i)))
def ctrl {n ν : ℕ} (x : State n ν) : ℂ := x (.inl (.inr (.inr ())))
def cells {n ν : ℕ} (x : State n ν) (i : Fin ν) : ℂ := x (.inr i)

def free {n : ℕ} (x : Fin n → ℂ) : ℂ[X] := ((degreeLTEquiv ℂ n).symm x).val

theorem free_coeff {n : ℕ} (x : Fin n → ℂ) (i : Fin n) : (free x).coeff i = x i :=
  congrFun ((degreeLTEquiv ℂ n).apply_symm_apply x) i

theorem free_mem {n : ℕ} (x : Fin n → ℂ) : free x ∈ degreeLT ℂ n :=
  ((degreeLTEquiv ℂ n).symm x).property

theorem free_natDegree {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) : (free x).natDegree < n := by
  by_cases hp : free x = 0
  · simpa [hp] using hn
  · have hd := mem_degreeLT.mp (free_mem x)
    rwa [degree_eq_natDegree hp, Nat.cast_lt] at hd

@[simp] theorem free_add {n : ℕ} (x y : Fin n → ℂ) : free (x+y) = free x + free y := by
  simp [free]
@[simp] theorem free_smul {n : ℕ} (a : ℂ) (x : Fin n → ℂ) : free (a • x) = a • free x := by
  simp [free]
@[simp] theorem free_zero {n : ℕ} : free (0 : Fin n → ℂ) = 0 := by simp [free]

def delayed {n : ℕ} : (ν : ℕ) → State n ν → ℂ
  | 0, x => (free (plant x)).eval 0
  | ν+1, x => cells x (Fin.last ν)

def command {n ν : ℕ} (β γ : ℂ) (x : State n ν) : ℂ :=
  Joint.Chain.slowCommand β γ (ctrl x) (delayed ν x)
    (Joint.Chain.modelReadout n (free (plant x) - free (err x)))

def output {n ν : ℕ} (β γ : ℂ) (x : State n ν) (φ : ℂ) : ℂ :=
  Joint.Chain.phaseOutput n (γ / n.factorial) (command β γ x) φ (free (plant x))

def insert {ν : ℕ} (v : ℂ) (η : Fin ν → ℂ) (i : Fin ν) : ℂ :=
  if hi : i.val = 0 then v else η ⟨i.val-1, by omega⟩

def step {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) : State n ν :=
  let u := command β γ x
  let p := Joint.Chain.held n (γ / n.factorial) u 1 (free (plant x))
  Sum.elim (Sum.elim ((E^m).mulVec (err x)) (Sum.elim (fun i : Fin n => p.coeff i) (fun _ => u/β)))
    (insert (output β γ x θ) (cells x))

private theorem model_combo (n : ℕ) (a : ℂ) (p q : ℂ[X]) :
    Joint.Chain.modelReadout n (a • p + q) =
      a * Joint.Chain.modelReadout n p + Joint.Chain.modelReadout n q := by
  unfold Joint.Chain.modelReadout Joint.Chain.outputRow
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [coeff_add, coeff_smul, smul_eq_mul]; ring

private theorem delayed_combo {n ν : ℕ} (a : ℂ) (x y : State n ν) :
    delayed ν (a • x+y) = a * delayed ν x + delayed ν y := by
  cases ν with
  | zero =>
    change (free (a • plant x+plant y)).eval 0 = _
    rw [free_add, free_smul, eval_add, eval_smul]
    rfl
  | succ ν => rfl

theorem command_combo {n ν : ℕ} (a β γ : ℂ) (x y : State n ν) :
    command β γ (a • x+y) = a * command β γ x + command β γ y := by
  unfold command Joint.Chain.slowCommand
  change _ * (_ + delayed ν (a • x+y) - _ * Joint.Chain.modelReadout n
    (free (a • plant x + plant y) - free (a • err x + err y))) / _ = _
  rw [delayed_combo, free_add, free_add, free_smul, free_smul,
    show a • free (plant x) + free (plant y) - (a • free (err x) + free (err y))
       = a • (free (plant x) - free (err x)) + (free (plant y) - free (err y)) by rw [smul_sub]; abel,
    model_combo]
  simp only [ctrl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem output_combo {n ν : ℕ} (a β γ θ : ℂ) (x y : State n ν) :
    output β γ (a • x+y) θ = a * output β γ x θ + output β γ y θ := by
  unfold output Joint.Chain.phaseOutput
  change (free (a • plant x + plant y)).eval θ + _ = _
  rw [free_add, free_smul, eval_add, eval_smul, command_combo, smul_eq_mul]; ring

private theorem held_combo {n : ℕ} (a k u v : ℂ) (p q : ℂ[X]) :
    Joint.Chain.held n k (a*u+v) 1 (a • p + q) =
      a • Joint.Chain.held n k u 1 p + Joint.Chain.held n k v 1 q := by
  simp only [Joint.Chain.held, Joint.Chain.freeShift, add_comp, smul_eq_C_mul, mul_comp, C_comp,
    mul_add, map_add, map_mul]
  ring

theorem step_combo {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ a : ℂ)
    (x y : State n ν) : step E m β γ θ (a • x + y) = a • step E m β γ θ x + step E m β γ θ y := by
  ext i
  rcases i with ((i | (i | i)) | i)
  · change ((E^m).mulVec (a • err x + err y)) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  · change (Joint.Chain.held n _ _ _ (free (a • plant x + plant y))).coeff i = _
    rw [free_add, free_smul, command_combo, held_combo, coeff_add, coeff_smul]; rfl
  · change command β γ (a • x+y) / β = a * (command β γ x / β) + command β γ y / β
    rw [command_combo]; ring
  · change insert _ _ i = a * insert _ _ i + insert _ _ i
    unfold insert
    split_ifs
    · exact output_combo _ _ _ _ _ _
    · rfl

def linearStep {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) :
    State n ν →ₗ[ℂ] State n ν where
  toFun := step E m β γ θ
  map_add' x y := by simpa using step_combo E m β γ θ 1 x y
  map_smul' a x := by
    have hz : step E m β γ θ (0 : State n ν) = 0 := by
      have hh := step_combo E m β γ θ 1 (0 : State n ν) 0
      simpa using (show step E m β γ θ (0 : State n ν) + 0 =
                        step E m β γ θ 0 + step E m β γ θ 0 by simpa using hh)
    simpa [hz] using step_combo E m β γ θ a x 0

def matrix {n : ℕ} (ν : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) :
    Matrix (Index n ν) (Index n ν) ℂ :=
  LinearMap.toMatrix' (linearStep E m β γ θ)

theorem matrix_action {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) : (matrix ν E m β γ θ).mulVec x = step E m β γ θ x := by
  rw [matrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl
/-- The order-n Taylor state is closed under the exact held update. -/
theorem held_mem {n : ℕ} (hn : 0 < n) (k u : ℂ) (v : Fin n → ℂ) :
    Joint.Chain.held n k u 1 (free v) ∈ degreeLT ℂ n := by
  apply (degreeLT ℂ n).add_mem
  · apply mem_degreeLT.mpr
    by_cases hz : Joint.Chain.freeShift 1 (free v) = 0
    · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
    apply (natDegree_lt_iff_degree_lt hz).mp
    apply natDegree_comp_le.trans_lt
    rw [natDegree_X_add_C, mul_one]; exact free_natDegree hn v
  · rw [← smul_eq_C_mul]
    apply (degreeLT ℂ n).smul_mem
    apply mem_degreeLT.mpr
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_pow]
    by_cases he : j=n
    · simp [he]
    · simp [he, Nat.choose_eq_zero_of_lt (by omega : n<j)]

/-- A polynomial of degree < n is determined by the stored coefficients. -/
theorem free_recovers {n : ℕ} {p : ℂ[X]} (hp : p ∈ degreeLT ℂ n) :
    free (fun i : Fin n => p.coeff i) = p :=
  congrArg Subtype.val ((degreeLTEquiv ℂ n).symm_apply_apply ⟨p,hp⟩)
end
end Joint.Frame
end CombinedSource68

/-! Source module Joint.ChainFrameResponse -/
section CombinedSource69

/-! Regular forced-command response of all finite physical states, including
the arbitrary observer block and the retained phase cells. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15

theorem unit_response_factor {n ν m : ℕ} (hn : 0 < n) (E : Matrix (Fin n) (Fin n) ℂ)
    {β γ θ : ℝ} (hb : (β:ℂ) ≠ 0) (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0)
    (h0 : ν=0 → θ=0) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hE : (E^m).charpoly.eval z ≠ 0) (x : State n ν)
    (hstep : z • x = Sum.elim (Sum.elim ((E^m).mulVec (err x))
      (Sum.elim (fun i : Fin n => (Joint.Chain.held n ((γ:ℂ)/n.factorial) 1 1
        (free (plant x))).coeff i) (fun _ => 1/(β:ℂ))))
      (insert (Joint.Chain.phaseOutput n ((γ:ℂ)/n.factorial) 1 θ (free (plant x))) (cells x))) :
    (z-1)^n*z^(ν+1)*(1-command β γ x) = (Joint.Chain.normalizedClosed n ν (β*γ) θ).eval z := by
  have he : z • err x = (E^m).mulVec (err x) := funext fun i => congrFun hstep (.inl (.inl i))
  have he0 : err x = 0 := by
    by_contra hne
    apply hE
    rw [charpoly_eval, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨err x, hne, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, he, sub_self]⟩
  have hv : z • plant x = (fun i : Fin n => (Joint.Chain.held n ((γ:ℂ)/n.factorial) 1 1 (free (plant x))).coeff i) :=
    funext fun i => congrFun hstep (.inl (.inr (.inl i)))
  have hp := congrArg free hv
  rw [free_recovers (held_mem hn _ _ _), free_smul, smul_eq_C_mul] at hp
  have hc : z*ctrl x=1/(β:ℂ) := congrFun hstep (.inl (.inr (.inr ())))
  have hcell : ∀ i, z*cells x i = insert (Joint.Chain.phaseOutput n ((γ:ℂ)/n.factorial) 1 θ (free (plant x))) (cells x) i :=
    fun i => congrFun hstep (.inr i)
  have hy : z^ν*delayed ν x=Joint.Chain.phaseOutput n ((γ:ℂ)/n.factorial) 1 θ (free (plant x)) := by
    cases ν with
    | zero => simp [delayed, Joint.Chain.phaseOutput, h0 rfl, zero_pow hn.ne']
    | succ k =>
      apply Joint.CellModes.last_cell
      · simpa [insert] using hcell 0
      · intro i; simpa [insert,Fin.val_succ] using hcell i.succ
  simpa only [command,he0,free_zero,sub_zero] using
    Joint.Chain.command_factor (free_natDegree hn _).le hb hz hz1 hden hp hc hy

end Joint.Frame
end
end CombinedSource69

/-! Source module Joint.FrameBase -/
section CombinedSource70

/-! Separating the scalar held command from the complete observer, controller,
plant and retained physical samples. The base has known characteristic
polynomial, and closing the physical frame is one rank-one matrix update. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15 Joint.Chain
variable {n : ℕ}

private def sampleRow (n : ℕ) (θ : ℂ) : Core n → ℂ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i : Fin n => θ^i.val) (fun _ => 0))

private def memoryFeed (n ν : ℕ) (θ : ℂ) : Matrix (Fin ν) (Core n) ℂ :=
  fun i j => if i.val=0 then sampleRow n θ j else 0

def base (ν : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (θ : ℂ) :
    Matrix (Index n ν) (Index n ν) ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (E^m) 0 0
      (Matrix.fromBlocks (shiftMatrix n 1) 0 0 (0 : Matrix Unit Unit ℂ))) 0
    (memoryFeed n ν θ) (delayShift ν)

def drive (n ν : ℕ) (β γ θ : ℂ) : Index n ν → ℂ :=
  Sum.elim (Sum.elim (fun _ => 0) (Sum.elim
    (fun i : Fin n => (C (γ/n.factorial)*((X+1)^n-X^n) : ℂ[X]).coeff i)
    (fun _ => 1/β)))
    (insert (γ/n.factorial*θ^n) 0)

def driveCol (n ν : ℕ) (β γ θ : ℂ) : Matrix (Index n ν) Unit ℂ :=
  fun i _ => drive n ν β γ θ i

def commandRow (n ν : ℕ) (β γ : ℂ) : Matrix Unit (Index n ν) ℂ :=
  fun _ j => command β γ (Pi.single j 1)

theorem commandRow_apply {ν : ℕ} (β γ : ℂ) (x : State n ν) :
    (commandRow n ν β γ *ᵥ x) () = command β γ x := by
  let f : State n ν →ₗ[ℂ] ℂ := {
    toFun := command β γ
    map_add' := fun a b => by simpa using command_combo 1 β γ a b
    map_smul' := fun a b => by
      have hh := command_combo 1 β γ (0 : State n ν) 0
      have hzero : command β γ (0 : State n ν)=0 := by simpa using hh
      simpa [hzero] using command_combo a β γ b 0 }
  have hx : (∑ j : Index n ν, x j • (Pi.single j 1 : State n ν)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  change ∑ j : Index n ν, f (Pi.single j 1) * x j = f x
  conv_rhs => rw [← hx, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem shiftMatrix_apply (p : Fin n → ℂ) (i : Fin n) :
    (shiftMatrix n 1 *ᵥ p) i = (freeShift 1 (free p)).coeff i := by
  change _ = ((∑ j : Fin n, monomial j (p j)).comp (X+C 1)).coeff i
  simp only [shiftMatrix, Matrix.mulVec, dotProduct, sum_comp, monomial_comp, finset_sum_coeff,
    coeff_C_mul, mul_comm]

private theorem memoryFeed_apply {ν : ℕ} (θ : ℂ) (x : State n ν) (i : Fin ν) :
    (memoryFeed n ν θ *ᵥ (x ∘ Sum.inl)) i =
      if i.val=0 then (free (plant x)).eval θ else 0 := by
  by_cases hi : i.val=0
  · have hh := eval_eq_sum_degreeLTEquiv (free_mem (plant x)) θ
    have hc (j : Fin n) : degreeLTEquiv ℂ n ⟨free (plant x),free_mem (plant x)⟩ j = plant x j :=
      free_coeff _ _
    simp only [hc] at hh
    simp [memoryFeed, hi, sampleRow, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hh,
      plant, mul_comm]
  · simp [memoryFeed, hi, Matrix.mulVec, dotProduct]

private theorem delayShift_apply {ν : ℕ} (v : Fin ν → ℂ) (i : Fin ν) :
    (delayShift ν *ᵥ v) i = if hi : i.val=0 then 0 else v ⟨i.val-1, by omega⟩ := by
  cases ν with
  | zero => exact Fin.elim0 i
  | succ ν =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [delayShift_mulVec_zero]
    · simp [delayShift_mulVec_succ]
      rfl

theorem base_action {ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (θ : ℂ)
    (x : State n ν) :
    (base ν E m θ).mulVec x =
      Sum.elim (Sum.elim ((E^m).mulVec (err x)) (Sum.elim
        (fun i : Fin n => (freeShift 1 (free (plant x))).coeff i) (fun _ => 0)))
        (insert ((free (plant x)).eval θ) (cells x)) := by
  simp only [base, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  ext i
  rcases i with ((i | (i | i)) | i)
  · rfl
  · exact shiftMatrix_apply _ _
  · rfl
  · change (memoryFeed n ν θ *ᵥ (x ∘ Sum.inl)) i +
      (delayShift ν *ᵥ (cells x)) i = insert ((free (plant x)).eval θ) (cells x) i
    rw [memoryFeed_apply, delayShift_apply, insert]
    split_ifs <;> simp

/-- State forced with an arbitrary scalar command u during this frame. -/
theorem forced_drive_action {ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) (u : ℂ) :
    (base ν E m θ).mulVec x + u • drive n ν β γ θ =
      Sum.elim (Sum.elim ((E^m).mulVec (err x)) (Sum.elim
        (fun i : Fin n => (held n (γ/n.factorial) u 1 (free (plant x))).coeff i)
        (fun _ => u/β)))
        (insert (phaseOutput n (γ/n.factorial) u θ (free (plant x))) (cells x)) := by
  rw [base_action]
  ext i
  rcases i with ((i | (i | i)) | i)
  · simp [drive, smul_eq_mul]
  · simp only [drive, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      held, coeff_add, coeff_C_mul, C_1]
    ring
  · simp [drive, div_eq_mul_inv, smul_eq_mul]
  · simp only [drive, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, insert, phaseOutput, smul_eq_mul]
    split_ifs <;> simp <;> ring

theorem unit_drive_action {ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) :
    (base ν E m θ).mulVec x + drive n ν β γ θ =
      Sum.elim (Sum.elim ((E^m).mulVec (err x)) (Sum.elim
        (fun i : Fin n => (held n (γ/n.factorial) 1 1 (free (plant x))).coeff i)
        (fun _ => 1/β)))
        (insert (phaseOutput n (γ/n.factorial) 1 θ (free (plant x))) (cells x)) := by
  simpa only [one_smul] using forced_drive_action E m β γ θ x 1

theorem closed_eq_base_add {ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) :
    matrix ν E m β γ θ = base ν E m θ + driveCol n ν β γ θ * commandRow n ν β γ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : State n ν := Pi.single j 1
  change _ *ᵥ x = _ *ᵥ x
  rw [matrix_action, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hh : driveCol n ν β γ θ *ᵥ commandRow n ν β γ *ᵥ x =
      command β γ x • drive n ν β γ θ := by
    ext i
    change ∑ j : Unit, _ = _
    simp [driveCol, commandRow_apply, smul_eq_mul, mul_comm]
  rw [hh, forced_drive_action]
  rfl

theorem base_charpoly (ν : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (θ : ℂ) :
    (base ν E m θ).charpoly = (E^m).charpoly * (X-1)^n * X^(ν+1) := by
  have hd : (delayShift ν).charpoly = X^ν := by
    apply Polynomial.funext
    intro z
    rw [charpoly_eval]
    exact (delayPencil_det ν z).trans (by simp)
  have h0 : (0 : Matrix Unit Unit ℂ).charpoly = X := by
    simp [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
  simp [base, Matrix.charpoly_fromBlocks_zero₁₂, shiftMatrix_charpoly, hd, h0, pow_succ]
  <;> ring

end Joint.Frame
end
end CombinedSource70

/-! Source module Joint.RawChain -/
section CombinedSource71

/-! Literal fast-tick memory of a held-input chain. Each frame inserts all
of its phase samples chronologically; the last cell is read at the next
frame boundary. The register may contain fewer than one frame of samples. -/
noncomputable section
namespace Joint.Chain
open Article15 Polynomial Matrix

/-- At every register age the modal identity follows by repeatedly peeling
off a complete frame of fast-tick shifts. -/
theorem fast_register_mode {d m : ℕ} (hm : 0 < m) (η : Fin d → ℂ) (sample : ℕ → ℂ)
    {z : ℂ} (h : registerEvolution η sample m = z • η) (i : Fin d) :
    z^(i.val/m+1) * η i = sample (m-1-i.val%m) := by
  have H (a : ℕ) (ha : a < d) :
      z^(a/m+1) * η ⟨a, ha⟩ = sample (m-1-a%m) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      have he := congrFun h (⟨a,ha⟩ : Fin d)
      rw [registerEvolution_formula] at he
      simp only [Pi.smul_apply, smul_eq_mul] at he
      by_cases hl : a < m
      · simpa only [hl, dif_pos, Nat.div_eq_of_lt hl, Nat.zero_add, pow_one,
          Nat.mod_eq_of_lt hl] using he.symm
      · have ham : m ≤ a := by omega
        have ha' : a-m < a := by omega
        have hh := ih (a-m) ha' (by omega)
        have hcell : η ⟨a-m, by omega⟩ = z * η ⟨a,ha⟩ := by simpa only [hl, dif_neg] using he
        rw [hcell, ← mul_assoc, ← pow_succ] at hh
        simpa only [Nat.div_eq_sub_div hm ham, Nat.mod_eq_sub_mod ham] using hh
  exact H i.val i.isLt

def rawFrames (m d : ℕ) := (d-1)/m+1
def rawPhase (m d : ℕ) := m-1-(d-1)%m

theorem fast_register_last_mode {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (η : Fin d → ℂ) (sample : ℕ → ℂ) {z : ℂ}
    (h : registerEvolution η sample m = z • η) :
    z^(rawFrames m d) * η (lastAge d hd) = sample (rawPhase m d) :=
  fast_register_mode hm η sample h (lastAge d hd)

theorem fast_register_mode_zero {d m : ℕ} (hm : 0 < m) (η : Fin d → ℂ)
    (sample : ℕ → ℂ) {z : ℂ} (hz : z ≠ 0) (h : registerEvolution η sample m = z • η)
    (hy : ∀ j, j < m → sample j = 0) : η = 0 := by
  ext i
  have he := fast_register_mode hm η sample h i
  have hj : m-1-i.val%m < m := by omega
  rw [hy _ hj] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz)

/-- The selected raw phase is j = mν-d, where ν = ceil(d/m). -/
theorem raw_delay_identity {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    rawPhase m d < m ∧ m*rawFrames m d = d+rawPhase m d := by
  have h := Nat.mod_add_div (d-1) m
  have hr := Nat.mod_lt (d-1) hm
  dsimp [rawPhase, rawFrames]
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- For the held chain the actual chronological samples give exactly the
phase equation used to eliminate the synchronized modal state. -/
theorem raw_held_phase_mode {n d m : ℕ} (hm : 0 < m) (hd : 0 < d) (k u : ℂ)
    (p : ℂ[X]) (η : Fin d → ℂ) {z : ℂ}
    (h : registerEvolution η (fun j => phaseOutput n k u ((j:ℂ)/m) p) m = z • η) :
    z^(rawFrames m d) * η (lastAge d hd) =
      phaseOutput n k u ((rawPhase m d:ℂ)/m) p :=
  fast_register_last_mode hm hd η _ h

/-- Exact, multiplicity-preserving raw-memory factor for a split observer/offline
state and an arbitrary concrete exposed realization. The synchronized block
contains all actual fast ages. -/
theorem raw_full_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ) (C : ℕ → Matrix Unit ι ℂ)
    (D : ℕ → Matrix Unit Unit ℂ) (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (E : Matrix κ κ ℂ) (L : Matrix (ι ⊕ Fin d) κ ℂ) :
    (Matrix.fromBlocks (E^m) 0 L (slowRegisterMatrix A B C D m d)).charpoly =
      (E^m).charpoly *
      (X^(d-rawFrames m d) *
      (X^(rawFrames m d) * A.charpoly - phaseNumerator A B (C (rawPhase m d)) (D (rawPhase m d)))) := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂, slowRegister_charpoly_for_delay A B C D m d hm hd,
    retainedClosure_charpoly]
  rfl

end Joint.Chain
end
end CombinedSource71

/-! Source module Joint.RawFrame -/
section CombinedSource72

/-! The concrete exposed matrices are read off from the actual one-cell frame
update on a free measurement input. Its core and phase maps reconstruct both
the literal fast register and the retained phase register. -/
noncomputable section
namespace Joint.Frame
open Matrix Article15
variable {n : ℕ}

def exposedA (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ) : Matrix (Core n) (Core n) ℂ :=
  fun i j => matrix 1 E m β γ 0 (.inl i) (.inl j)
def exposedB (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ) : Matrix (Core n) Unit ℂ :=
  fun i _ => matrix 1 E m β γ 0 (.inl i) (.inr 0)
def exposedC (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) : Matrix Unit (Core n) ℂ :=
  fun _ j => matrix 1 E m β γ θ (.inr 0) (.inl j)
def exposedD (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) : Matrix Unit Unit ℂ :=
  fun _ _ => matrix 1 E m β γ θ (.inr 0) (.inr 0)

def withInput (core : Core n → ℂ) (b : ℂ) : State n 1 := Sum.elim core (fun _ => b)

theorem exposed_core_action (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ)
    (x : Core n → ℂ) (b : ℂ) (i : Core n) :
    (exposedA E m β γ *ᵥ x) i + exposedB E m β γ i () * b =
      step E m β γ 0 (withInput x b) (.inl i) := by
  have H := congrFun (matrix_action E m β γ 0 (withInput x b)) (.inl i)
  simpa only [exposedA, exposedB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_one, withInput, Sum.elim_inl, Sum.elim_inr] using H

theorem exposed_phase_action (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : Core n → ℂ) (b : ℂ) :
    (exposedC E m β γ θ *ᵥ x) () + exposedD E m β γ θ () () * b =
      output β γ (withInput x b) θ := by
  have H := congrFun (matrix_action E m β γ θ (withInput x b)) (.inr 0)
  simpa only [exposedC, exposedD, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_one, withInput, Sum.elim_inl, Sum.elim_inr] using H

/-- The state matrix with all d fast delay cells. -/
def rawMatrix (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ) :
    Matrix (Index n d) (Index n d) ℂ :=
  slowRegisterMatrix (exposedA E m β γ) (exposedB E m β γ)
    (fun j => exposedC E m β γ ((j:ℂ)/m)) (fun j => exposedD E m β γ ((j:ℂ)/m)) m d

/-- Its multiplication really evaluates the physical core update and shifts
the chronological physical samples into memory, one fast tick at a time. -/
theorem rawMatrix_action {d : ℕ} (hd : 0 < d) (E : Matrix (Fin n) (Fin n) ℂ)
    (m : ℕ) (β γ : ℂ) (x : Core n → ℂ) (η : Fin d → ℂ) :
    rawMatrix d E m β γ *ᵥ Sum.elim x η =
      let s := withInput x (η (lastAge d hd))
      Sum.elim (fun i => step E m β γ 0 s (.inl i))
        (registerEvolution η (fun j => output β γ s ((j:ℂ)/m)) m) := by
  rw [rawMatrix, slowRegisterMatrix_mulVec _ _ _ _ m d hd]
  simp only [exposed_core_action, exposed_phase_action]

private theorem delayOutput_apply (v : ℕ) (x : Fin (v+1) → ℂ) :
    (delayOutput v *ᵥ x) () = x (Fin.last v) := by
  simp [delayOutput, Matrix.mulVec, single_dotProduct]

private theorem delayInput_apply (v : ℕ) (x : Unit → ℂ) :
    delayInput v *ᵥ x = Pi.single 0 (x ()) := by
  ext i
  simp [delayInput, Matrix.mulVec, dotProduct, Matrix.replicateCol, Pi.single_apply]

theorem retained_matrix_eq (v : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ) :
    retainedClosure (exposedA E m β γ) (exposedB E m β γ)
      (exposedC E m β γ θ) (exposedD E m β γ θ) v = matrix (v+1) E m β γ θ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : State n (v+1) := Pi.single j 1
  change _ *ᵥ x = _ *ᵥ x
  rw [matrix_action, retainedClosure, Matrix.fromBlocks_mulVec]
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec]
  let a := x ∘ Sum.inl
  let η := x ∘ Sum.inr
  let y := η (Fin.last v)
  have he (i : Core n) : step E m β γ 0 (withInput a y) (.inl i) =
      step E m β γ θ x (.inl i) := rfl
  have ho : output β γ (withInput a y) θ = output β γ x θ := rfl
  ext i
  rcases i with i|i
  · change (exposedA E m β γ *ᵥ a) i +
      (exposedB E m β γ *ᵥ (delayOutput v *ᵥ η)) i = _
    have hb : (exposedB E m β γ *ᵥ (delayOutput v *ᵥ η)) i =
        exposedB E m β γ i () * y := by
      change ∑ j : Unit, _ = _
      simp [delayOutput_apply, y]
    rw [hb, exposed_core_action, he]
  · change (delayInput v *ᵥ (exposedC E m β γ θ *ᵥ a)) i +
      ((delayShift (v+1) *ᵥ η) i +
      (delayInput v *ᵥ (exposedD E m β γ θ *ᵥ (delayOutput v *ᵥ η))) i) =
      insert (output β γ x θ) η i
    have hd : (exposedD E m β γ θ *ᵥ (delayOutput v *ᵥ η)) () =
        exposedD E m β γ θ () () * y := by
      change ∑ j : Unit, _ = _
      simp [delayOutput_apply, y]
    rw [delayInput_apply, delayInput_apply, hd]
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [delayShift_mulVec_zero, insert, ← ho, y] using exposed_phase_action E m β γ θ a y
    · simp [delayShift_mulVec_succ, insert, Pi.single_apply, Fin.succ_ne_zero]
      rfl

/-- Every omitted fast-age coordinate contributes exactly one zero root.
This equality retains multiplicities, including coincident zero roots. -/
theorem rawMatrix_charpoly {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ) :
    (rawMatrix d E m β γ).charpoly =
      Polynomial.X^(d-Joint.Chain.rawFrames m d) *
      (matrix (Joint.Chain.rawFrames m d) E m β γ ((Joint.Chain.rawPhase m d:ℂ)/m)).charpoly := by
  rw [rawMatrix, slowRegister_charpoly_for_delay _ _ _ _ m d hm hd, retained_matrix_eq]
  rfl

theorem rawMatrix_schur_of_retained {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ)
    (hs : SchurStable
      (matrix (Joint.Chain.rawFrames m d) E m β γ ((Joint.Chain.rawPhase m d:ℂ)/m)).charpoly) :
    SchurStable (rawMatrix d E m β γ).charpoly := by
  rw [rawMatrix_charpoly hd hm]
  exact schur_X_pow_mul hs _

end Joint.Frame
end
end CombinedSource72

/-! Source module Joint.TransportFrameSpectrum -/
section CombinedSource73

/-! Eigenvectors of the physical frame map satisfy the modal equations of
the held chain, of the predictor, and of the literal transport memory. -/
namespace Joint.Frame
open Polynomial Matrix Article15
noncomputable section

def ModeExclusion (n ν : ℕ) (β γ θ : ℂ) : Prop :=
  ∀ (z u c y : ℂ) (p : ℂ[X]), 1 ≤ ‖z‖ → p.natDegree < n →
    C z*p = Joint.Chain.held n (γ/n.factorial) u 1 p →
    z*c = u/β →
    u = β*(c+y-2*(Joint.Chain.modelReadout n p+γ*u)) →
    z^ν*y = Joint.Chain.phaseOutput n (γ/n.factorial) u θ p →
    p=0 ∧ c=0 ∧ u=0 ∧ y=0

theorem matrix_schur_of_modal {n ν m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    (β γ θ : ℂ) (hden : 1+2*β*γ ≠ 0) (h0 : ν=0 → θ=0)
    (exclude : ModeExclusion n ν β γ θ) : SchurStable (matrix ν E m β γ θ).charpoly := by
  classical
  intro z hz
  by_contra! hnorm
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; linarith
  rw [charpoly_eval] at hz
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at he
  have hstep : step E m β γ θ x = z • x := (matrix_action E m β γ θ x).symm.trans (sub_eq_zero.mp he).symm
  have herr : (E^m).mulVec (err x) = z • err x := funext fun i => congrFun hstep (.inl (.inl i))
  have he0 : err x = 0 := by
    by_contra hne
    have hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E^m).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      exact ⟨err x, hne, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, herr, sub_self]⟩
    exact (not_lt_of_ge hnorm) (Joint.Chain.schur_error_power E hE hm z ((charpoly_eval _ _).trans hdet))
  have hp : C z * free (plant x) = Joint.Chain.held n (γ/n.factorial) (command β γ x) 1 (free (plant x)) := by
    have hvec : (fun i : Fin n => (Joint.Chain.held n (γ/n.factorial) (command β γ x) 1 (free (plant x))).coeff i)
        = z • plant x := funext fun i => congrFun hstep (.inl (.inr (.inl i)))
    have hh := congrArg free hvec
    rw [free_recovers (held_mem hn _ _ _), free_smul, smul_eq_C_mul] at hh
    exact hh.symm
  have hctrl : z*ctrl x = command β γ x / β := (congrFun hstep (.inl (.inr (.inr ())))).symm
  have hu : command β γ x = β*(ctrl x+delayed ν x-2*(Joint.Chain.modelReadout n (free (plant x))+γ*command β γ x)) := by
    apply (Joint.Chain.slowCommand_unique hden).mpr
    simp [command, he0]
  have hc : ∀ i, z*cells x i = insert (output β γ x θ) (cells x) i :=
    fun i => (congrFun hstep (.inr i)).symm
  have hd : z^ν * delayed ν x = output β γ x θ := by
    cases ν with
    | zero =>
      simp [delayed, output, Joint.Chain.phaseOutput, h0 rfl, zero_pow hn.ne']
    | succ k =>
      apply Joint.CellModes.last_cell
      · simpa [insert] using hc 0
      · intro i
        simpa [insert,Fin.val_succ] using hc i.succ
  obtain ⟨hp0, hctrl0, hu0, hy0⟩ := exclude z _ _ _ _ hnorm (free_natDegree hn _) hp hctrl hu hd
  have hcell0 : cells x = 0 := by
    cases ν with
    | zero => funext i; exact Fin.elim0 i
    | succ k =>
      apply Joint.CellModes.zero_cells _ hz0
      · have ho : output β γ x θ = 0 := by simp [output, Joint.Chain.phaseOutput, hp0, hu0]
        simpa [insert, ho] using hc 0
      · intro i; simpa [insert,Fin.val_succ] using hc i.succ
  apply hx
  funext i
  rcases i with ((i | (i | i)) | i)
  · exact congrFun he0 i
  · have h := congrArg (fun p : ℂ[X] => p.coeff i.val) hp0
    simpa [free_coeff] using h
  · cases i; exact hctrl0
  · exact congrFun hcell0 i
end
end Joint.Frame
end CombinedSource73

/-! Source module Joint.TransportStability -/
section CombinedSource74

/-! Spectral stability of the actual chronological physical frame matrix,
including every internal state and every retained phase sample. -/
namespace Joint.Frame
open Matrix
noncomputable section

theorem matrix_schur {n ν m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ θ : ℝ} (hβ : 0 < β) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < β*γ)
    (h0 : ν=0 → θ=0) : Article15.SchurStable (matrix ν E m β γ θ).charpoly := by
  have hp : 0 < β*γ := lt_trans (by positivity) hq
  have hd : (1:ℝ)+2*β*γ ≠ 0 := by nlinarith
  apply matrix_schur_of_modal hn hm E hE _ _ _ (by exact_mod_cast hd) (fun h => by simp [h0 h])
  intro z u c y p hz hdeg hplant hstate hcmd hdelay
  exact Joint.Chain.chain_mode_zero hn hβ hθ hθ' hq hz hdeg hplant hstate hcmd hdelay

theorem real_delay_matrix_schur {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ H τ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) (hH : 0 < H) (hτ : 0 ≤ τ) :
    Article15.SchurStable (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly :=
  matrix_schur hn hm E hE hβ (Transport.phase_mem hH hτ).1 (Transport.phase_mem hH hτ).2.le hq
    (Transport.zero_lag_phase hH hτ)

end
end Joint.Frame
end CombinedSource74

/-! Source module Joint.RawStability -/
section CombinedSource75

namespace Joint.Frame
open Article15 Matrix
noncomputable section

/-- Internal exponential stability for the literal fast-grid delay memory
under the physical chain gain and observer hypotheses. -/
theorem raw_schur {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) :
    SchurStable (rawMatrix d E m β γ).charpoly := by
  apply rawMatrix_schur_of_retained hd hm
  let θ : ℝ := (Joint.Chain.rawPhase m d : ℝ)/m
  have he : (θ:ℂ) = (Joint.Chain.rawPhase m d:ℂ)/m := by simp [θ]
  rw [← he]
  apply matrix_schur hn hm E hE hβ (by dsimp [θ]; positivity) _ hq
  · intro h
    simp [Joint.Chain.rawFrames] at h
  · apply (div_le_one (by exact_mod_cast hm)).mpr
    exact_mod_cast (Joint.Chain.raw_delay_identity hm hd).1.le

theorem raw_internal_exponential {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) :
    ∃ K q : ℝ, 0<K ∧ 0<q ∧ q<1 ∧ ∀ (x : State n d) (k : ℕ) (i : Index n d),
      ‖((rawMatrix d E m β γ ^ k) *ᵥ x) i‖ ≤ K*q^k*‖x‖ :=
  state_exponential_of_charpoly_schur _ (raw_schur hn hd hm E hE hβ hq)

end
end Joint.Frame
end CombinedSource75

/-! Source module Joint.ChainFrameCharacteristic -/
section CombinedSource76

/-! Characteristic polynomial of the chronological held-input chain,
including every internal state and every zero of redundant memory. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15 Joint.Chain

theorem retained_physical_characteristic {n ν m : ℕ} (hn : 0 < n)
    (E : Matrix (Fin n) (Fin n) ℂ) {β γ θ : ℝ} (hb : (β:ℂ) ≠ 0)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) (h0 : ν=0 → θ=0) :
    (matrix ν E m β γ θ).charpoly = (E^m).charpoly * normalizedClosed n ν (β*γ) θ := by
  let A := base ν E m θ
  let b := drive n ν β γ θ
  have ha := base_charpoly ν E m θ
  change A.charpoly = _ at ha
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOf_isRoot A.charpoly_monic.ne_zero).infinite_compl.mono
  intro z hz
  change A.charpoly.eval z ≠ 0 at hz
  have hbase := congrArg (fun r : Polynomial ℂ => r.eval z) ha
  simp only [eval_mul, eval_pow, eval_sub, eval_X,eval_one] at hbase
  have hprod := hz
  rw [hbase] at hprod
  have hE : (E^m).charpoly.eval z ≠ 0 := by intro h; simp [h] at hprod
  have hz0 : z ≠ 0 := by intro h; simp [h] at hprod
  have hz1 : z ≠ 1 := by intro h; simp [h,zero_pow hn.ne'] at hprod
  let x := (z • (1 : Matrix (Index n ν) (Index n ν) ℂ)-A)⁻¹ *ᵥ b
  have hx : z • x = A *ᵥ x + b := forcing_resolvent_state A b hz
  have hs := unit_response_factor hn E hb hden h0 hz0 hz1 hE x
    (hx.trans (unit_drive_action E m β γ θ x))
  change (matrix ν E m β γ θ).charpoly.eval z = _
  rw [closed_eq_base_add,rank_one_eval _ _ _ hz,eval_mul]
  change A.charpoly.eval z * (1-(commandRow n ν β γ *ᵥ x) ()) = _
  rw [commandRow_apply,hbase,←hs]
  ring

theorem raw_physical_characteristic {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) {β γ : ℝ} (hb : (β:ℂ) ≠ 0)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) :
    (rawMatrix d E m β γ).charpoly =
      (E^m).charpoly * X^(d-rawFrames m d) *
      normalizedClosed n (rawFrames m d) (β*γ) ((rawPhase m d:ℝ)/m) := by
  rw [rawMatrix_charpoly hd hm]
  have h0 : rawFrames m d = 0 → (rawPhase m d:ℝ)/m = 0 := by simp [rawFrames]
  have hcast : ((rawPhase m d:ℂ)/m)=(((rawPhase m d:ℝ)/m:ℝ):ℂ) := by simp
  rw [hcast, retained_physical_characteristic hn E hb hden h0]
  ring

private theorem factor_radius {P Q : Polynomial ℂ} (h : Q ≠ 0) :
    rootRadius P ≤ rootRadius (Q*P) := by
  by_cases hp : P=0
  · simp [hp,rootRadius]
  have hr := Polynomial.roots_mul (mul_ne_zero h hp)
  unfold rootRadius
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_mono
  intro z hz
  simp only [Multiset.mem_toFinset,hr,Multiset.mem_add] at *
  exact Or.inr hz

/-- An uncancelled slow root in the physical raw state attains the stated
finite-delay lower bound, even if a scalar input-output transfer cancels it. -/
theorem raw_finite_delay_bound {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) {β γ : ℝ} (hβ : 0 < β) (hq : 0 < β*γ)
    (hν : 1 < rawFrames m d) :
    let ν := rawFrames m d
    let θ := (rawPhase m d:ℝ)/m
    (β*γ*(1-θ)^n/((1+2*(β*γ))*n.factorial))^(((n+ν:ℕ):ℝ)⁻¹) ≤
      rootRadius (rawMatrix d E m β γ).charpoly := by
  have hbr : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hdenR : 1+2*β*γ ≠ 0 := by nlinarith
  have hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0 := by exact_mod_cast hdenR
  dsimp only
  rw [raw_physical_characteristic hn hd hm E hbr hden]
  apply (phase_slow_bound n _ hq _ hν).trans (factor_radius
    (mul_ne_zero (E^m).charpoly_monic.ne_zero (pow_ne_zero _ X_ne_zero)))
  exact (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast (raw_delay_identity hm hd).1.le)

open Filter
open scoped Topology

theorem raw_fixed_phase_indices {m j : ℕ} (hj : j < m) (k : ℕ) :
    0 < m*(k+1)-j ∧ rawFrames m (m*(k+1)-j)=k+1 ∧ rawPhase m (m*(k+1)-j)=j := by
  have hm : 0 < m := by omega
  have hd : m*(k+1)=m*k+m := by ring
  have he : m*(k+1)-j-1 = (m-1-j)+m*k := by rw [hd]; omega
  have ht : m-1-j < m := by omega
  refine ⟨by rw [hd]; omega, ?_, ?_⟩
  · rw [rawFrames,he,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt ht,zero_add]
  · rw [rawPhase,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]; omega

/-- At every fixed fast-grid phase the full physical spectral radius tends
to one, despite full internal stability at each fixed delay. -/
theorem raw_fixed_phase_slow_limit {n m j : ℕ} (hn : 0 < n) (hj : j < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) :
    Tendsto (fun k : ℕ => rootRadius (rawMatrix (m*(k+1)-j) E m β γ).charpoly)
      atTop (𝓝 1) := by
  have hm : 0 < m := by omega
  have hpos : 0 < β*γ := (by positivity : 0 < (2:ℝ)^(n+1)).trans hq
  have hdenR : 1+2*β*γ ≠ 0 := by nlinarith
  have hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0 := by exact_mod_cast hdenR
  have hb : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  let θ := (j:ℝ)/m
  have ht : θ < 1 := (div_lt_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hj)
  have hl := (phase_slow_limit n hq (by dsimp [θ]; positivity) ht).comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro k
    obtain ⟨hd,hν,hj'⟩ := raw_fixed_phase_indices hj k
    change rootRadius (normalizedClosed n (k+1) (β*γ) θ) ≤
      rootRadius (rawMatrix (m*(k+1)-j) E m β γ).charpoly
    rw [raw_physical_characteristic hn hd hm E hb hden,hν,hj']
    exact factor_radius (mul_ne_zero (E^m).charpoly_monic.ne_zero (pow_ne_zero _ X_ne_zero))
  · intro k
    exact (rootRadius_lt_one (raw_schur hn (raw_fixed_phase_indices hj k).1 hm E hE hβ hq)).le

end Joint.Frame
end
end CombinedSource76

/-! Source module Joint.ChainExposed -/
section CombinedSource77

/-! Identification of the uncancelled exposed numerator and denominator from
the same physical realization. The one-frame and two-frame delay identities
isolate the open characteristic polynomial without a minimality assumption. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15 Joint.Chain

theorem exposed_physical_polynomials {n m : ℕ} (hn : 0 < n)
    (E : Matrix (Fin n) (Fin n) ℂ) {β γ θ : ℝ} (hb : (β:ℂ) ≠ 0)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) :
    (exposedA E m β γ).charpoly = (E^m).charpoly * openMonic n (β*γ) ∧
    phaseNumerator (exposedA E m β γ) (exposedB E m β γ)
      (exposedC E m β γ θ) (exposedD E m β γ θ) =
      (E^m).charpoly * (X * factoredNum n (β*γ) θ) := by
  let A := exposedA E m β γ
  let B := exposedB E m β γ
  let Y := exposedC E m β γ θ
  let D := exposedD E m β γ θ
  let N := phaseNumerator A B Y D
  let e := (E^m).charpoly
  let p := openMonic n (β*γ)
  let r := X*factoredNum n (β*γ) θ
  have H (v : ℕ) : X^(v+1)*A.charpoly-N = e * (X^(v+1)*p-r) := by
    have H := retained_physical_characteristic (ν:=v+1) (m:=m) hn E hb hden (θ:=θ) (by omega)
    rw [← retained_matrix_eq, retainedClosure_charpoly, ← normalized_identity] at H
    simpa only [closurePolynomial,pow_one,A,B,Y,D,N,e,p,r] using H
  have h1 := H 0
  have h2 := H 1
  norm_num only [zero_add, pow_one, Nat.reduceAdd] at h1 h2
  have hX : (X^2-X : Polynomial ℂ) ≠ 0 := by
    intro he
    have hh := congrArg (fun f : Polynomial ℂ => f.eval 2) he
    norm_num at hh
  have diff : (X^2-X)*(A.charpoly-e*p)=0 := by linear_combination h2-h1
  have hA := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left hX)
  refine ⟨hA, ?_⟩
  change N=e*r
  linear_combination X*hA-h1

/-- Transfer to the held command, with the measurement path opened at b.
The equality is obtained from the sampled plant, its BE row, and the integral
controller, before dividing by either transfer polynomial. -/
theorem open_command_response {n : ℕ} {β γ : ℝ} (hb : (β:ℂ) ≠ 0)
    {z c b u : ℂ} {p : Polynomial ℂ} (hp : p.natDegree ≤ n)
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hplant : C z*p = held n ((γ:ℂ)/n.factorial) u 1 p)
    (hstate : z*c=u/(β:ℂ))
    (hcontroller : u=(β:ℂ)*(c+b-2*(modelReadout n p+(γ:ℂ)*u))) :
    ((Phase.zDen n (β*γ)).map (algebraMap ℝ ℂ)).eval z * u =
      (β:ℂ)*z*(z-1)^n*b := by
  let s := z⁻¹
  let a := (1-s)^n
  let M := modelReadout n p+(γ:ℂ)*u
  have hc : (β:ℂ)*c=s*u := by
    dsimp [s]; field_simp [hb,hz] at hstate ⊢; linear_combination hstate
  have hm : a*M=(γ:ℂ)*u := model_mode_output hp hz hz1 hplant
  have hu : (1-s)*u=(β:ℂ)*(b-2*M) := by linear_combination hcontroller+hc
  have hD : Phase.den n (β*γ) s*u=(β:ℂ)*a*b := by
    simp only [Phase.den, Complex.ofReal_mul, pow_succ]
    change (a*(1-s)+2*((β:ℂ)*γ))*u = _
    linear_combination a*hu-2*(β:ℂ)*hm
  have ha : z^n*a=(z-1)^n := by dsimp [a,s]; rw [← mul_pow]; congr 1; field_simp
  rw [eval_map, Phase.eval_zDen _ _ hz, ← ha, pow_succ]
  change z^n*z*Phase.den n (β*γ) s*u = _
  linear_combination z^n*z*hD

/-- Neither 0 nor 1 is a zero of the exposed denominator when q is nonzero.
Consequently the command numerator and denominator have no common factor. -/
theorem open_command_coprime (n : ℕ) {β q : ℝ} (hb : β ≠ 0) (hq : q ≠ 0) :
    IsCoprime (C (β:ℂ)*X*(X-1)^n) ((Phase.zDen n q).map (algebraMap ℝ ℂ)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp only [coe_aeval_eq_eval, eval_mul, eval_C, eval_X,eval_pow,eval_sub,eval_one,
    eval_map, Phase.zDen, eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X,eval₂_sub,eval₂_one,
    map_mul, map_ofNat]
  have hb' : (β:ℂ) ≠ 0 := by exact_mod_cast hb
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  by_cases hz : z=0
  · subst z; right; simp
  by_cases h1 : z=1
  · subst z; right; simp [hq']
  · left; exact mul_ne_zero (mul_ne_zero hb' hz) (pow_ne_zero _ (sub_ne_zero.mpr h1))

end Joint.Frame
end
end CombinedSource77

/-! Source module Joint.ChainCommandResponse -/
section CombinedSource78

/-! The actual solved held command of the opened finite-state realization,
evaluated at its resolvent, for an external input of unit amplitude. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15 Joint.Chain

theorem physical_command_resolvent {n m : ℕ} (hn : 0 < n)
    (E : Matrix (Fin n) (Fin n) ℂ) {β γ : ℝ} (hb : (β:ℂ) ≠ 0)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hA : (exposedA E m β γ).charpoly.eval z ≠ 0) :
    let A := exposedA E m β γ
    let B := exposedB E m β γ
    let x := (z • (1 : Matrix (Core n) (Core n) ℂ)-A)⁻¹ *ᵥ (fun i => B i ())
    command β γ (withInput x 1) =
      (β:ℂ)*z*(z-1)^n/((Phase.zDen n (β*γ)).map (algebraMap ℝ ℂ)).eval z := by
  classical
  let A := exposedA E m β γ
  let B := exposedB E m β γ
  let x := (z • (1 : Matrix (Core n) (Core n) ℂ)-A)⁻¹ *ᵥ (fun i => B i ())
  let v := withInput x 1
  let u := command β γ v
  have H := (exposed_physical_polynomials (m:=m) (θ:=0) hn E hb hden).1
  have hEval := congrArg (fun p : Polynomial ℂ => p.eval z) H
  simp only [eval_mul] at hEval
  have hprod := hA
  rw [hEval] at hprod
  have hE : (E^m).charpoly.eval z ≠ 0 := left_ne_zero_of_mul hprod
  have hD : ((Phase.zDen n (β*γ)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro he
    have hh := right_ne_zero_of_mul hprod
    exact hh (by simp [openMonic,he])
  have hres : z • x=A *ᵥ x+(fun i => B i ()) := forcing_resolvent_state A _ hA
  have hstep (i : Core n) : z*x i = step E m β γ 0 v (.inl i) := by
    have he := exposed_core_action E m β γ x 1 i
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,A,B,v,mul_one] using
      (congrFun hres i).trans (by simpa only [mul_one] using he)
  have he : z • err v = (E^m).mulVec (err v) := funext fun i => hstep (.inl i)
  have he0 : err v=0 := by
    by_contra hne
    apply hE
    rw [charpoly_eval, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨err v,hne,by rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,he,sub_self]⟩
  have hpv : z • plant v = (fun i : Fin n => (held n ((γ:ℂ)/n.factorial) u 1 (free (plant v))).coeff i) :=
    funext fun i => hstep (.inr (.inl i))
  have hp := congrArg free hpv
  rw [free_recovers (held_mem hn _ _ _),free_smul,smul_eq_C_mul] at hp
  have hc : z*ctrl v=u/(β:ℂ) := hstep (.inr (.inr ()))
  have hu : u=(β:ℂ)*(ctrl v+1-2*(modelReadout n (free (plant v))+(γ:ℂ)*u)) := by
    apply (slowCommand_unique hden).mpr
    have hdel : delayed 1 v=1 := rfl
    simp only [u,command,he0,free_zero,sub_zero,hdel]
  have ho := open_command_response hb (free_natDegree hn _).le hz hz1 hp hc hu
  change u=_
  rw [eq_div_iff hD,mul_comm]
  simpa only [mul_one] using ho

end Joint.Frame
end
end CombinedSource78

/-! Source module Joint.ChainJordan -/
section CombinedSource79

/-! The single Jordan chain of the unsynchronized physical shift, in Newton's
binomial basis. The j-th coordinate polynomial has exact degree j, and its
forward difference is its predecessor. -/
noncomputable section
namespace Joint.Chain
open Polynomial

def jordanVector (h : ℂ) (j : ℕ) : Polynomial ℂ :=
  C ((j.factorial:ℂ)⁻¹) * (descPochhammer ℂ j).comp (C h⁻¹*X)

theorem jordanVector_samples {h : ℂ} (hh : h ≠ 0) (a j : ℕ) :
    (jordanVector h j).eval ((a:ℂ)*h) = (a.choose j : ℂ) := by
  simp only [jordanVector, eval_mul, eval_C, eval_comp, eval_X]
  rw [show h⁻¹*((a:ℂ)*h) = a by field_simp, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

theorem jordanVector_degree {h : ℂ} (hh : h ≠ 0) (j : ℕ) :
    (jordanVector h j).degree = j := by
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hc : (C h⁻¹*X : Polynomial ℂ).natDegree=1 := by rw [natDegree_C_mul (inv_ne_zero hh),natDegree_X]
  have hn : (jordanVector h j).natDegree=j := by
    rw [jordanVector,natDegree_C_mul (inv_ne_zero hf),natDegree_comp,descPochhammer_natDegree,hc,mul_one]
  have hne : jordanVector h j ≠ 0 := by
    intro he
    have := jordanVector_samples hh j j
    simp [he] at this
  rw [degree_eq_natDegree hne,hn]

theorem jordanVector_independent {h : ℂ} (hh : h ≠ 0) (n : ℕ) :
    LinearIndependent ℂ (fun i : Fin n => jordanVector h i.val) := by
  let S : Polynomial.Sequence ℂ := ⟨jordanVector h, jordanVector_degree hh⟩
  exact S.linearIndependent.comp Fin.val Fin.val_injective

theorem jordanVector_zero (h : ℂ) : jordanVector h 0=1 := by simp [jordanVector]

theorem jordanVector_step {h : ℂ} (hh : h ≠ 0) (j : ℕ) :
    freeShift h (jordanVector h (j+1)) = jordanVector h (j+1)+jordanVector h j := by
  have hi : Function.Injective (fun a : ℕ => (a:ℂ)*h) := by
    intro a b he
    exact Nat.cast_inj.mp (mul_right_cancel₀ hh he)
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨a,rfl⟩
  change (freeShift h (jordanVector h (j+1))).eval ((a:ℂ)*h) = _
  rw [freeShift, eval_comp, eval_add, eval_X,eval_C, show (a:ℂ)*h+h=((a+1:ℕ):ℂ)*h by push_cast; ring]
  rw [jordanVector_samples hh (a+1) (j+1), eval_add, jordanVector_samples hh, jordanVector_samples hh, Nat.choose_succ_succ, Nat.cast_add, add_comm]

end Joint.Chain
end
end CombinedSource79

/-! Source module Joint.Consequences -/
section CombinedSource80
/-! Scalar frequency estimates, induced signal-norm inequalities, and DC gains. -/
noncomputable section
namespace Joint.Consequences
/-- Each multiplication by the return corresponds to one more correction. -/
theorem correction_remainder (t : ℂ) (ht : t ≠ 1) (k : ℕ) :
    (1-t)⁻¹ - ∑ i ∈ Finset.range k, t^i = t^k/(1-t) := by
  have he := geom_sum_mul_neg t k
  have hd : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp
  linear_combination -he
theorem correction_tail {t : ℂ} {μ : ℝ} (hb : ‖t‖ ≤ μ) (hc : μ < 1) (k : ℕ) :
    ‖(1-t)⁻¹ - ∑ i ∈ Finset.range k, t^i‖ ≤ μ^k/(1-μ) := by
  have hnorm : 1-μ ≤ ‖1-t‖ := by
    have := norm_sub_norm_le (1:ℂ) t
    rw [norm_one] at this
    linarith
  have ht : t ≠ 1 := by rintro rfl; simp at hb; linarith
  rw [correction_remainder t ht, norm_div, norm_pow]
  exact div_le_div₀ (pow_nonneg ((norm_nonneg t).trans hb) k) (pow_le_pow_left₀ (norm_nonneg t) hb k)
    (by linarith) hnorm
/-- The disturbance at the cut, the other phase output, and the control.
Taking E = ℓ₂ gives precisely the three sequence bounds. -/
theorem disturbance_bounds {E : Type*} [NormedAddCommGroup E]
    {v e w z u : E} {μ g : ℝ} (hμ : 0 ≤ μ) (hc : μ < 1) (hg : 0 ≤ g)
    (feedback : v = w+e) (hw : ‖w‖ ≤ μ*‖v‖) (hz : ‖z‖ ≤ μ*‖v‖) (hu : ‖u‖ ≤ g*‖v‖) :
    ‖v‖ ≤ ‖e‖/(1-μ) ∧ ‖z‖ ≤ μ/(1-μ)*‖e‖ ∧ ‖u‖ ≤ g/(1-μ)*‖e‖ := by
  have hv : ‖v‖ ≤ ‖e‖/(1-μ) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have := calc ‖v‖ = ‖w+e‖ := congrArg norm feedback
                 _ ≤ ‖w‖+‖e‖ := norm_add_le ..
    linarith
  exact ⟨hv, (hz.trans (mul_le_mul_of_nonneg_left hv hμ)).trans_eq (by ring),
          (hu.trans (mul_le_mul_of_nonneg_left hv hg)).trans_eq (by ring)⟩
theorem equilibrium {r b yp yf yfm ys u f g p : ℝ} (hr : r ≠ 0)
    (loop : b = r+yp+yf-yfm-ys) (copy : yfm=yf)
    (slow : ys=f*b) (control : u=g*b) (plant : yp=p*u) :
    (1+f-p*g)*b=r ∧ yp/r=p*g/(1+f-p*g) ∧ u/r=g/(1+f-p*g) := by
  subst yfm; subst ys; subst yp; subst u
  have he : (1+f-p*g)*b=r := by linear_combination loop
  have hd : 1+f-p*g ≠ 0 := fun h => hr (by simpa [h] using he.symm)
  refine ⟨he, ?_, ?_⟩ <;> apply (div_eq_div_iff hr hd).2 <;> rw [← he] <;> ring
theorem calibrated {p g f : ℝ} (hp : p*g ≠ 0) (hd : 1+f-p*g ≠ 0) :
    ((1+f-p*g)/(p*g))*(p*g/(1+f-p*g))=1 := by rw [div_mul_div_cancel₀ hp, div_self hd]
theorem normalized_gains (p : ℝ) :
    p*1/(1+1-p*1) = p/(2-p) ∧ (1:ℝ)/(1+1-p*1)=1/(2-p) := by norm_num
theorem normalized_error (e : ℝ) (he : e ≠ 1) :
    (1+e)/(2-(1+e))-1 = 2*e/(1-e) := by
  have : 1-e ≠ 0 := sub_ne_zero.mpr he.symm
  rw [show (2:ℝ)-(1+e)=1-e by ring]
  field_simp
  ring
theorem mismatch_gain {μ q a : ℝ} (ha : 0<a) (hμ : 0≤μ) (hu : μ<2)
    (hq : a/(2-μ)<q) : 0<2*q-a ∧ μ*q/(2*q-a)<1 := by
  have h := (div_lt_iff₀ (by linarith : 0<2-μ)).mp hq
  have hq' : 0<q := (div_pos ha (by linarith)).trans hq
  have hd : 0<2*q-a := by nlinarith [mul_nonneg hμ hq'.le]
  exact ⟨hd,(div_lt_iff₀ hd).mpr (by nlinarith)⟩
end Joint.Consequences
end
end CombinedSource80

/-! Source module Joint.TransportDynamics -/
section CombinedSource81

/-! Exact causal realization of a channel preceding a slow sampler. The model
accepts arbitrary physical frame dynamics, including an observer, provided
the command and phase-output calculations use the arriving measurement. -/
namespace Joint.Transport
noncomputable section

/-- Positive-lag retained realization. At each frame the newest actual phase
output is inserted at the head and the controller reads the oldest cell. -/
def storedLoop {X Y : Type*} (ν : ℕ) (θ : ℝ) (advance : X → Y → X)
    (output : X → Y → ℝ → Y) : X × (Fin (ν + 1) → Y) → X × (Fin (ν + 1) → Y) :=
  fun s =>
    let y := s.2 (Fin.last ν)
    (advance s.1 y, Fin.cons (output s.1 y θ) (fun i : Fin ν => s.2 i.castSucc))

def loopFrames {X Y : Type*} {ν : ℕ} (H τ : ℝ) (advance : X → Y → X)
    (output : X → Y → ℝ → Y) (x : X) (past : ℝ → Y) :
    ℕ → X × (Fin (ν+1) → Y) :=
  fun k => (storedLoop ν (phase H τ) advance output)^[k]
    (x, packet past H (phase H τ) (ν + 1) 0)

def loopTrace {X Y : Type*} {ν : ℕ} (H τ : ℝ) (advance : X → Y → X)
    (output : X → Y → ℝ → Y) (x : X) (past : ℝ → Y) : ℝ → Y :=
  traceFromFrames H past fun k φ =>
    let s := loopFrames (ν:=ν) H τ advance output x past k
    output s.1 (s.2 (Fin.last ν)) φ

theorem loop_packet_exact {X Y : Type*} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) {ν : ℕ}
    (hlag : frameLag H τ = ν+1) (advance : X → Y → X) (output : X → Y → ℝ → Y)
    (x : X) (past : ℝ → Y) (k : ℕ) (i : Fin (ν+1)) :
    (loopFrames H τ advance output x past k).2 i =
      packet (loopTrace (ν:=ν) H τ advance output x past) H (phase H τ) (ν+1) k i := by
  induction k generalizing i with
  | zero =>
    change packet past _ _ _ _ i = _
    have hi : i.val < frameLag H τ := by rw [hlag]; exact i.isLt
    have hslot := (initial_slot_time hH hτ ⟨i.val,hi⟩).2
    unfold packet loopTrace
    simp only [Nat.cast_zero, zero_sub]
    exact (trace_negative _ _ _ hslot).symm
  | succ k ih =>
    rw [loopFrames, Function.iterate_succ_apply']
    induction i using Fin.cases with
    | zero =>
      rw [packet_push]
      simp only [storedLoop, Fin.cons_zero]
      unfold loopTrace
      rw [trace_phase hH _ _ k (phase_mem hH hτ).1 (phase_mem hH hτ).2]
      rfl
    | succ i =>
      rw [packet_shift]
      simp only [storedLoop, Fin.cons_succ]
      exact ih i.castSucc

/-- Each observation supplied to the controller equals the physical output
transported by τ seconds, including all frames that read the initial history. -/
theorem stored_loop_reads_transport {X Y : Type*} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    {ν : ℕ} (hlag : frameLag H τ = ν+1) (advance : X → Y → X) (output : X → Y → ℝ → Y)
    (x : X) (past : ℝ → Y) (k : ℕ) :
    (loopFrames (ν:=ν) H τ advance output x past k).2 (Fin.last ν) =
      loopTrace (ν:=ν) H τ advance output x past ((k:ℝ)*H-τ) :=
  (loop_packet_exact hH hτ hlag advance output x past k _).trans (packet_read _ hH hlag k)

/-- With no delay the frame-start sensor is independent of the new command.
All future real phases are generated by the same held frame dynamics. -/
theorem zero_loop_reads_transport {X Y : Type*} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (hlag : frameLag H τ = 0) (advance : X → Y → X) (sense : X → Y)
    (output : X → Y → ℝ → Y) (h0 : ∀ s y, output s y 0 = sense s) (x : X) (past : ℝ → Y)
    (k : ℕ) :
    let frame := fun k : ℕ => (fun s => advance s (sense s))^[k] x
    sense (frame k) =
      traceFromFrames H past (fun j φ => output (frame j) (sense (frame j)) φ) ((k:ℝ)*H-τ) := by
  dsimp only
  rw [transport_sample hH hτ, hlag, zero_lag_phase hH hτ hlag]
  simp [h0]

end
end Joint.Transport
end CombinedSource81

/-! Source module Joint.TransportPhysical -/
section CombinedSource82
/-! Construction of the actual chronological physical trace, its sampled feedback
and its whole-channel estimate from the Schur property of the same matrix. -/
namespace Joint.Frame
open Matrix
noncomputable section

def outputLM {n ν : ℕ} (β γ θ : ℂ) : State n ν →ₗ[ℂ] ℂ where
  toFun x := output β γ x θ
  map_add' x y := by simpa using output_combo 1 β γ θ x y
  map_smul' a x := by
    have hz : output β γ (0 : State n ν) θ = 0 := by
      have hh := output_combo 1 β γ θ (0 : State n ν) 0
      simpa using hh
    simpa [hz] using output_combo a β γ θ x 0

def outputRow {n ν : ℕ} (β γ : ℂ) (i : Index n ν) (φ : ℝ) : ℂ :=
  output β γ (Pi.single i (1 : ℂ)) φ

theorem output_expand {n ν : ℕ} (β γ : ℂ) (x : State n ν) (φ : ℝ) :
    output β γ x φ = ∑ i, outputRow β γ i φ * x i := by
  have hx : ∑ i, x i • (Pi.single i (1 : ℂ) : State n ν) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]
  change outputLM β γ φ x = _
  conv_lhs => rw [← hx]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact mul_comm _ _

theorem continuous_output_row {n ν : ℕ} (β γ : ℂ) (i : Index n ν) :
    Continuous (outputRow β γ i) := by
  unfold outputRow output Joint.Chain.phaseOutput
  fun_prop

def trajectory {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) (k : ℕ) : State n ν := (matrix ν E m β γ θ ^ k).mulVec x

theorem trajectory_succ {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ θ : ℂ)
    (x : State n ν) (k : ℕ) :
    trajectory E m β γ θ x (k+1) = step E m β γ θ (trajectory E m β γ θ x k) := by
  rw [trajectory, pow_succ', ← Matrix.mulVec_mulVec, matrix_action]; rfl

def trace {n : ℕ} (H τ : ℝ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ)
    (physical : Core n → ℂ) (past : ℝ → ℂ) : ℝ → ℂ :=
  Transport.traceFromFrames H past fun k φ =>
    output β γ (trajectory E m β γ (Transport.phase H τ)
      (Transport.startState physical past H τ) k) φ

theorem trace_eq {n : ℕ} (H τ : ℝ) (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ)
    (physical : Core n → ℂ) (past : ℝ → ℂ) :
    trace H τ E m β γ physical past =
      Transport.closedTrace H τ (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ))
        (outputRow β γ) physical past := by
  unfold trace Transport.closedTrace
  apply congrArg (Transport.traceFromFrames H past)
  funext k φ
  exact output_expand _ _ _ _

theorem chronological_history_decay {n : ℕ} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ)
    (hs : Article15.SchurStable (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖trace H τ E m β γ physical past (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖physical‖ B := by
  simpa only [trace_eq] using
    Transport.closedTrace_decay hH hτ _ hs (outputRow β γ) (fun i => (continuous_output_row β γ i).continuousOn)

/-- Every stored cell equals an actual phase value of the physical trace. -/
theorem physical_packet {n ν : ℕ} {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (hlag : Transport.frameLag H τ = ν) (E : Matrix (Fin n) (Fin n) ℂ)
    (m : ℕ) (β γ : ℂ) (physical : Core n → ℂ) (past : ℝ → ℂ) (k : ℕ) (i : Fin ν) :
    let θ := Transport.phase H τ
    let x := Sum.elim physical (Transport.packet past H θ ν 0)
    let traj := trajectory E m β γ θ x
    let v := Transport.traceFromFrames H past (fun j φ => output β γ (traj j) φ)
    cells (traj k) i = Transport.packet v H θ ν k i := by
  dsimp only
  cases ν with
  | zero => exact Fin.elim0 i
  | succ l =>
    induction k generalizing i with
    | zero =>
      simp only [trajectory, pow_zero, Matrix.one_mulVec, cells, Sum.elim_inr, Transport.packet, Nat.cast_zero, zero_sub]
      have hslot := (Transport.initial_slot_time hH hτ ⟨i.val, by rw [hlag]; exact i.isLt⟩).2
      exact (Transport.trace_negative _ _ _ hslot).symm
    | succ k ih =>
      rw [trajectory_succ]
      induction i using Fin.cases with
      | zero =>
        rw [Transport.packet_push, Transport.trace_phase hH _ _ k (Transport.phase_mem hH hτ).1 (Transport.phase_mem hH hτ).2]
        simp [step,cells,insert]
      | succ i =>
        rw [Transport.packet_shift]
        simpa [step,cells,insert] using ih i.castSucc

/-- The measured value in the command computation is the transported physical
output at the frame start, with transport occurring before the slow sampler. -/
theorem physical_measured_value {n : ℕ} (hn : 0<n) {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ) (physical : Core n → ℂ)
    (past : ℝ → ℂ) (k : ℕ) :
    let ν := Transport.frameLag H τ
    let θ := Transport.phase H τ
    delayed ν (trajectory E m β γ θ (Transport.startState physical past H τ) k) =
      trace H τ E m β γ physical past ((k:ℝ)*H-τ) := by
  have general (ν : ℕ) (hlag : Transport.frameLag H τ = ν) :
      let θ := Transport.phase H τ
      let x := Sum.elim physical (Transport.packet past H θ ν 0)
      let traj := trajectory E m β γ θ x
      delayed ν (traj k) =
        Transport.traceFromFrames H past (fun j φ => output β γ (traj j) φ) ((k:ℝ)*H-τ) := by
    dsimp only
    cases ν with
    | zero =>
      rw [Transport.transport_sample hH hτ, hlag]
      simp [delayed, output, Joint.Chain.phaseOutput, Transport.zero_lag_phase hH hτ hlag, zero_pow hn.ne']
    | succ l =>
      exact (physical_packet hH hτ hlag E m β γ physical past k (Fin.last l)).trans
        (Transport.packet_read _ hH hlag k)
  exact general _ rfl
end
end Joint.Frame
end CombinedSource82

/-! Source module Joint.TransportCorollary -/
section CombinedSource83

/-! Corollary B.1: direct application to the chronological plant, predictor and
observer, with a continuous transport channel preceding the slow sampler. -/
namespace Joint.Frame
noncomputable section

theorem real_delay_stability {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ H τ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) (hH : 0 < H) (hτ : 0 ≤ τ) :
    let ν := Transport.frameLag H τ
    let θ := Transport.phase H τ
    (∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ k (i : Index n ν),
      ‖trajectory E m β γ θ (Transport.startState physical past H τ) k i‖ ≤
        C * ρ^k * max ‖physical‖ B) ∧
    (∀ (physical : Core n → ℂ) (past : ℝ → ℂ) k,
      delayed ν (trajectory E m β γ θ (Transport.startState physical past H τ) k) =
        trace H τ E m β γ physical past ((k:ℝ)*H-τ)) ∧
    (∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖trace H τ E m β γ physical past (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖physical‖ B) := by
  dsimp only
  have hs := real_delay_matrix_schur hn hm E hE hβ hq hH hτ
  obtain ⟨C,ρ,hC,hρ,hr,hstate⟩ := Article15.state_exponential_of_charpoly_schur _ hs
  refine ⟨⟨C,ρ,hC,hρ,hr,?_⟩, physical_measured_value hn hH hτ E m β γ,
    chronological_history_decay hH hτ E m β γ hs⟩
  intro physical past B hist k i
  exact (hstate _ k i).trans (mul_le_mul_of_nonneg_left (Transport.startState_bound physical past hH hτ hist) (by positivity))

end
end Joint.Frame
end CombinedSource83

/-! Source module Joint.TransportIntersample -/
section CombinedSource84
/-! Intersample internal coordinates of the physical held chain. The observer
has a discrete local state at each fast tick. The physical jet evolves
continuously throughout the hold interval. -/
namespace Joint.Frame
open Matrix Polynomial
noncomputable section

/-- Tagged readout: physical Taylor coordinates, fast local model coordinates,
held command, and controller memory. -/
abbrev Internal (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit ⊕ Unit

def jet {n ν : ℕ} (β γ : ℂ) (x : State n ν) (φ : ℝ) (i : Fin n) : ℂ :=
  (Joint.Chain.held n (γ/n.factorial) (command β γ x) φ (free (plant x))).coeff i

def within {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ) (m j : ℕ)
    (x : State n ν) (φ : ℝ) : Internal n → ℂ :=
  Sum.elim (jet β γ x φ) (Sum.elim (fun i => jet β γ x ((j:ℝ)/m) i - ((E^j).mulVec (err x)) i)
    (Sum.elim (fun _ => command β γ x) (fun _ => ctrl x)))

private theorem jet_combo {n ν : ℕ} (β γ a : ℂ) (x y : State n ν) (φ : ℝ) (i : Fin n) :
    jet β γ (a • x+y) φ i = a * jet β γ x φ i + jet β γ y φ i := by
  have hh (k u v : ℂ) (p q : ℂ[X]) :
      Joint.Chain.held n k (a*u+v) φ (a • p+q) =
        a • Joint.Chain.held n k u φ p + Joint.Chain.held n k v φ q := by
    simp only [Joint.Chain.held, Joint.Chain.freeShift, add_comp, smul_eq_C_mul, mul_comp, C_comp,
      mul_add, map_add, map_mul]
    ring
  unfold jet
  change (Joint.Chain.held n _ _ _ (free (a • plant x+plant y))).coeff i = _
  rw [free_add, free_smul, command_combo, hh, coeff_add, coeff_smul, smul_eq_mul]

theorem within_combo {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (β γ a : ℂ) (m j : ℕ)
    (x y : State n ν) (φ : ℝ) (i : Internal n) :
    within E β γ m j (a • x+y) φ i = a * within E β γ m j x φ i + within E β γ m j y φ i := by
  rcases i with i | (i | (i | i))
  · exact jet_combo .. 
  · simp only [within, Sum.elim_inr, Sum.elim_inl, jet_combo]
    change _ - ((E^j).mulVec (a • err x + err y)) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · exact command_combo .. 
  · rfl

def withinLM {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ) (m j : ℕ)
    (φ : ℝ) (i : Internal n) : State n ν →ₗ[ℂ] ℂ where
  toFun x := within E β γ m j x φ i
  map_add' x y := by simpa using within_combo E β γ 1 m j x y φ i
  map_smul' a x := by
    have hz : within E β γ m j (0 : State n ν) φ i = 0 := by
      simpa using within_combo E β γ 1 m j (0 : State n ν) 0 φ i
    simpa [hz] using within_combo E β γ a m j x 0 φ i

theorem within_continuous {n ν : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ) (m j : ℕ)
    (x : State n ν) (i : Internal n) : Continuous (fun φ => within E β γ m j x φ i) := by
  rcases i with i | (i | (i | i))
  · simp only [within, Sum.elim_inl, jet, Joint.Chain.held, Joint.Chain.freeShift, coeff_add,
      coeff_C_mul, coeff_sub, coeff_X_add_C_pow, ← taylor_apply, taylor_coeff]
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The frame-spectral condition alone controls every coordinate throughout
the hold interval for all bounded initial transport histories. -/
theorem intersample_decay_of_schur {n m : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    {β γ H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (hs : Article15.SchurStable (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly) :
    let θ := Transport.phase H τ
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (j : Fin m) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Internal n, ‖within E β γ m j (trajectory E m β γ θ
        (Transport.startState physical past H τ) k) φ i‖ ≤ C * ρ^k * max ‖physical‖ B := by
  classical
  dsimp only
  let ν := Transport.frameLag H τ
  let I := Index n ν
  let J := Fin m × Internal n
  let basisVec := fun (i : I) => (Pi.single i (1 : ℂ) : State n ν)
  let row := fun (b : J × I) (φ : ℝ) => within E β γ m b.1.1.val (basisVec b.2) φ b.1.2
  obtain ⟨L,hL,hrows⟩ := Transport.continuous_phase_envelope row
    (fun b => (within_continuous E β γ m b.1.1 _ _).continuousOn)
  obtain ⟨C,ρ,hC,hρ,hr,hframe⟩ := Article15.state_exponential_of_charpoly_schur _ hs
  have hstate (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ)
      (hist : ∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) (k : ℕ) (i : I) :
      ‖trajectory E m β γ (Transport.phase H τ) (Transport.startState physical past H τ) k i‖ ≤
        C*ρ^k*max ‖physical‖ B :=
    (hframe _ k i).trans (mul_le_mul_of_nonneg_left
      (Transport.startState_bound physical past hH hτ hist) (by positivity))
  refine ⟨1 + (Fintype.card I:ℝ)*L*C,ρ,by positivity,hρ,hr,?_⟩
  intro physical past B hist k j φ h0 h1 i
  let x := trajectory E m β γ (Transport.phase H τ) (Transport.startState physical past H τ) k
  let F : State n ν →ₗ[ℂ] ℂ := withinLM E β γ m j φ i
  have hx : ∑ l : I, x l • basisVec l = x := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single (z : I)]
    · simp [basisVec]
    · intro l _ hl; simp [basisVec, Pi.single_apply, hl, Ne.symm hl]
    · simp
  have hb (l : I) : ‖F (basisVec l)‖ ≤ L :=
    (Finset.single_le_sum (f:=fun b : J × I => ‖row b φ‖) (fun b _ => norm_nonneg _)
      (Finset.mem_univ ((j,i),l))).trans (hrows φ ⟨h0,h1⟩)
  have hM : 0 ≤ max ‖physical‖ B := (norm_nonneg physical).trans (le_max_left _ _)
  change ‖F x‖ ≤ _
  calc ‖F x‖ = ‖∑ l : I, x l • F (basisVec l)‖ := by conv_lhs => rw [← hx, map_sum]; simp only [map_smul]
       _ ≤ ∑ l : I, ‖x l • F (basisVec l)‖ := norm_sum_le _ _
       _ ≤ ∑ _l : I, (C * ρ^k * max ‖physical‖ B) * L := by
         apply Finset.sum_le_sum; intro l _
         rw [norm_smul]; exact mul_le_mul (hstate physical past B hist k l) (hb l) (norm_nonneg _) (by positivity)
       _ ≤ _ := by
         simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
         nlinarith [mul_nonneg (pow_nonneg hρ.le k) hM]

theorem internal_intersample_decay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ H τ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) (hH : 0 < H) (hτ : 0 ≤ τ) :
    let θ := Transport.phase H τ
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (j : Fin m) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Internal n, ‖within E β γ m j (trajectory E m β γ θ
        (Transport.startState physical past H τ) k) φ i‖ ≤ C * ρ^k * max ‖physical‖ B :=
  intersample_decay_of_schur E hH hτ (real_delay_matrix_schur hn hm E hE hβ hq hH hτ)

/-- The internal intersample estimate in real physical time t=(k+φ)H. -/
theorem intersample_time_decay_of_schur {n m : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    {β γ H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ)
    (hs : Article15.SchurStable (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (j : Fin m) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Internal n, ‖within E β γ m j (trajectory E m β γ (Transport.phase H τ)
        (Transport.startState physical past H τ) k) φ i‖ ≤
        M * Real.exp (-a * (((k : ℝ)+φ)*H)) * max ‖physical‖ B := by
  obtain ⟨C,ρ,hC,hρ,hr,hstate⟩ := intersample_decay_of_schur E hH hτ hs
  let a := -(Real.log ρ/H)
  have ha : 0 < a := neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hρ hr) hH)
  refine ⟨C*Real.exp (-Real.log ρ),a,mul_pos hC (Real.exp_pos _),ha,?_⟩
  intro physical past B hist k j φ h0 h1 i
  apply (hstate physical past B hist k j φ h0 h1 i).trans
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg physical).trans (le_max_left _ _))
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_log hρ, ← Real.exp_nat_mul, Real.exp_log hρ]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have he : -a*(((k:ℝ)+φ)*H) = Real.log ρ*((k:ℝ)+φ) := by
    dsimp [a]; field_simp <;> ring
  rw [he]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (Real.log_neg hρ hr).le (sub_nonneg.mpr h1)]

theorem intersample_time_decay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ H τ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) (hH : 0 < H) (hτ : 0 ≤ τ) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (j : Fin m) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Internal n, ‖within E β γ m j (trajectory E m β γ (Transport.phase H τ)
        (Transport.startState physical past H τ) k) φ i‖ ≤
        M * Real.exp (-a * (((k : ℝ)+φ)*H)) * max ‖physical‖ B :=
  intersample_time_decay_of_schur E hH hτ (real_delay_matrix_schur hn hm E hE hβ hq hH hτ)

end
end Joint.Frame
end CombinedSource84

/-! Source module Joint.Observer -/
section CombinedSource85
/-! An explicit local deadbeat observer in the free-output polynomial coordinates of
the held integrator. Order is written `n+1` to cover all strictly positive orders. -/
noncomputable section
namespace Joint.Observer
open Polynomial
variable {F : Type*} [Field F] [CharZero F]
def node {n : ℕ} (h : F) (i : Fin (n+1)) : F := -((i.val : F)+1)*h
theorem node_injective {n : ℕ} {h : F} (hh : h ≠ 0) : Function.Injective (node (n:=n) h) := by
  intro i j hij
  apply Fin.ext
  have he := mul_right_cancel₀ hh hij
  unfold node at hij
  change -((i.val : F)+1) = -((j.val : F)+1) at he
  exact_mod_cast (add_right_cancel (neg_inj.mp he) : (i.val : F) = j.val)
def injection (n : ℕ) (h : F) : F[X] :=
  Lagrange.basis Finset.univ (node (n:=n) h) 0
def step (n : ℕ) (h : F) (p : F[X]) : F[X] :=
  p.comp (X + C h) - C (p.eval 0) * injection n h
theorem degree_step {n : ℕ} {h : F} (hh : h ≠ 0) {p : F[X]} (hp : p.natDegree ≤ n) :
    (step n h p).natDegree ≤ n := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (natDegree_comp_le.trans (by simpa using hp))
  · apply (natDegree_C_mul_le ..).trans
    unfold injection
    rw [Lagrange.natDegree_basis (node_injective hh).injOn (Finset.mem_univ _)]
    simp
theorem iterate_degree {n : ℕ} {h : F} (hh : h ≠ 0) {p : F[X]} (hp : p.natDegree ≤ n) (k : ℕ) :
    ((step n h)^[k] p).natDegree ≤ n := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact degree_step hh ih
theorem iterate_vanishes {n : ℕ} {h : F} (hh : h ≠ 0) (p : F[X]) (k : ℕ)
    (i : Fin (n+1)) (hi : i.val < k) : ((step n h)^[k] p).eval (node h i) = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, eval_sub, eval_comp, eval_add, eval_X, eval_C,
      eval_mul, eval_C]
    by_cases hz : i = 0
    · subst i
      have hnode : node (n:=n) h 0 + h = 0 := by simp [node]
      rw [hnode, injection, Lagrange.eval_basis_self (node_injective hh).injOn (Finset.mem_univ _)]
      ring
    · have hp : 0 < i.val := by
        exact Nat.pos_of_ne_zero (fun he => hz (Fin.ext (show i.val = 0 from he)))
      let j : Fin (n+1) := ⟨i.val-1, by omega⟩
      have hj : j.val+1=i.val := by dsimp [j]; omega
      have hj' : (j.val : F)+1=i.val := by exact_mod_cast hj
      have hnode : node h i+h=node h j := by unfold node; rw [← hj']; ring
      rw [hnode, ih j (by omega), injection, Lagrange.eval_basis_of_ne (Ne.symm hz) (Finset.mem_univ _)]
      ring
/-- In n+1 samples a single fixed injection clears every initial error polynomial. -/
theorem deadbeat {n : ℕ} {h : F} (hh : h ≠ 0) {p : F[X]} (hp : p.natDegree ≤ n) :
    (step n h)^[n+1] p = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (node_injective (n:=n) hh)
  · intro i; exact iterate_vanishes hh p _ i i.isLt
  · simpa using Nat.lt_succ_of_le (iterate_degree hh hp (n+1))
/-- Installed on the actual local sensor update, the injection clears the mismatch. -/
theorem physical_deadbeat {n : ℕ} {h : ℂ} (hh : h ≠ 0) (k u : ℂ)
    (x : ℂ[X] × ℂ[X]) (hx : (Chain.mismatch x).natDegree ≤ n) :
    Chain.mismatch ((Chain.observerTick (n+1) k u h (injection n h))^[n+1] x) = 0 := by
  rw [Chain.mismatch_frame]
  exact deadbeat hh hx
end Joint.Observer
end
end CombinedSource85

/-! Source module Joint.TransportObserver -/
section CombinedSource86
/-! Fast local synchronization in the same coefficient coordinates as the frame
matrix. Time is normalized to the frame period. -/
namespace Joint.Frame
open Matrix Polynomial
noncomputable section

def observerErrorOp {n : ℕ} (h : ℂ) (L : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ where
  toFun x i := (Joint.Chain.errorTick h (free L) (free x)).coeff i
  map_add' x y := by
    funext i
    simp [Joint.Chain.errorTick, Joint.Chain.freeShift, add_comp, add_mul, coeff_sub, coeff_add]; ring
  map_smul' a x := by
    funext i
    simp [Joint.Chain.errorTick, Joint.Chain.freeShift, smul_eq_C_mul, C_mul_comp, coeff_sub, coeff_C_mul]
    rw [mul_assoc, coeff_C_mul, coeff_C_mul]
    ring

def observerErrorMatrix {n : ℕ} (h : ℂ) (L : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix' (observerErrorOp h L)

private theorem error_mem {n : ℕ} (hn : 0 < n) (h : ℂ) (L x : Fin n → ℂ) :
    Joint.Chain.errorTick h (free L) (free x) ∈ degreeLT ℂ n := by
  apply (degreeLT ℂ n).sub_mem
  · apply mem_degreeLT.mpr
    by_cases hz : Joint.Chain.freeShift h (free x) = 0
    · rw [hz,degree_zero]; exact WithBot.bot_lt_coe _
    apply (natDegree_lt_iff_degree_lt hz).mp
    apply natDegree_comp_le.trans_lt
    rw [natDegree_X_add_C, mul_one]
    exact free_natDegree hn x
  · rw [← smul_eq_C_mul]
    exact (degreeLT ℂ n).smul_mem _ (free_mem L)

theorem observerErrorMatrix_action {n : ℕ} (hn : 0 < n) (h : ℂ) (L x : Fin n → ℂ) :
    free ((observerErrorMatrix h L).mulVec x) = Joint.Chain.errorTick h (free L) (free x) := by
  rw [observerErrorMatrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact free_recovers (error_mem hn h L x)

theorem observerErrorMatrix_power {n : ℕ} (hn : 0 < n) (m : ℕ) (h : ℂ) (L x : Fin n → ℂ) :
    free (((observerErrorMatrix h L)^m).mulVec x) = (Joint.Chain.errorTick h (free L))^[m] (free x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, observerErrorMatrix_action hn, ih,
      Function.iterate_succ_apply']

theorem observerErrorMatrix_physical {n : ℕ} (hn : 0 < n) (m : ℕ) (k u h : ℂ)
    (L x w : Fin n → ℂ) :
    Joint.Chain.mismatch ((Joint.Chain.observerTick n k u h (free L))^[m] (free x, free x - free w)) =
      free (((observerErrorMatrix h L)^m).mulVec w) := by
  rw [Joint.Chain.mismatch_frame, observerErrorMatrix_power hn]
  simp [Joint.Chain.mismatch]

end
end Joint.Frame
end CombinedSource86

/-! Source module Joint.TransportParameters -/
section CombinedSource87

/-! Publication statements in physical units: h is the local fast period, H=m h
is the held controller period, K is the plant gain and kI the integral gain. -/
namespace Joint.Frame
noncomputable section

def period (m : ℕ) (h : ℝ) : ℝ := m*h
def paperBeta (m : ℕ) (h kI : ℝ) : ℝ := kI * period m h
def paperGamma (n m : ℕ) (h K : ℝ) : ℝ := K * (period m h)^n

theorem physical_gain_identity (n m : ℕ) (h K kI : ℝ) :
    paperBeta m h kI * paperGamma n m h K = K * kI * (period m h)^(n+1) := by
  simp only [paperBeta, paperGamma, pow_succ]; ring

theorem normalized_fast_tick {m : ℕ} (hm : 0 < m) {h : ℝ} (hh : 0 < h) :
    h / period m h = 1/(m:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold period; apply (div_eq_div_iff (mul_ne_zero hm' hh.ne') hm').2; ring

/-- The observer matrix represents the actual fast error step in frame-time coordinates. -/
def paperObserver {n : ℕ} (m : ℕ) (h : ℝ) (L : Fin n → ℂ) :=
  observerErrorMatrix ((h / period m h : ℝ) : ℂ) L

/-- All raw fast cells are retained for positive delays. A zero delay uses the
at-frame-start physical sensor and has no memory or instantaneous command term. -/
def gridMatrix {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (β γ : ℂ) :
    (d : ℕ) → Matrix (Index n d) (Index n d) ℂ
  | 0 => matrix 0 E m β γ 0
  | d+1 => rawMatrix (d+1) E m β γ

/-- Theorem 5.1 in the plant and controller parameters, including d=0. -/
theorem paper_grid_stability {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {h K kI : ℝ} (hh : 0 < h) (hI : 0 < kI)
    (hg : (2:ℝ)^(n+1) < K*kI*(period m h)^(n+1))
    (L : Fin n → ℂ) (hE : Article15.SchurStable (paperObserver m h L).charpoly) (d : ℕ) :
    let F := gridMatrix (paperObserver m h L) m (paperBeta m h kI) (paperGamma n m h K) d
    Article15.SchurStable F.charpoly ∧
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (x : State n d) (k : ℕ) (i : Index n d),
        ‖((F^k).mulVec x) i‖ ≤ C*ρ^k*‖x‖ := by
  dsimp only
  have hH : 0 < period m h := mul_pos (by exact_mod_cast hm) hh
  have hb : 0 < paperBeta m h kI := mul_pos hI hH
  rw [← physical_gain_identity] at hg
  suffices hs : Article15.SchurStable (gridMatrix (paperObserver m h L) m
      (paperBeta m h kI) (paperGamma n m h K) d).charpoly from
    ⟨hs, Article15.state_exponential_of_charpoly_schur _ hs⟩
  cases d with
  | zero => exact matrix_schur hn hm _ hE hb (θ:=0) le_rfl zero_le_one hg (fun _ => rfl)
  | succ d => exact raw_schur hn (Nat.zero_lt_succ d) hm _ hE hb hg

/-- Corollary B.1 in physical units, with the time and gain scalings applied.
The first assertion identifies the feedback sample, the second estimates the
whole transport window, the third estimates all within-frame internal outputs. -/
theorem paper_real_delay_stability {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {h K kI τ : ℝ} (hh : 0 < h) (hI : 0 < kI) (hτ : 0 ≤ τ)
    (hg : (2:ℝ)^(n+1) < K*kI*(period m h)^(n+1))
    (L : Fin n → ℂ) (hE : Article15.SchurStable (paperObserver m h L).charpoly) :
    let H := period m h
    let E := paperObserver m h L
    let β := paperBeta m h kI
    let γ := paperGamma n m h K
    let ν := Transport.frameLag H τ
    let θ := Transport.phase H τ
    Article15.SchurStable (matrix ν E m β γ θ).charpoly ∧
    (∀ (physical : Core n → ℂ) (past : ℝ → ℂ) k,
      delayed ν (trajectory E m β γ θ (Transport.startState physical past H τ) k) =
        trace H τ E m β γ physical past ((k:ℝ)*H-τ)) ∧
    (∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      0 ≤ B → (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) →
      ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ τ →
        ‖trace H τ E m β γ physical past (t-u)‖ ≤ M * Real.exp (-a*t) * max ‖physical‖ B) ∧
    (∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (j : Fin m) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Internal n, ‖within E β γ m j (trajectory E m β γ θ
        (Transport.startState physical past H τ) k) φ i‖ ≤
        M * Real.exp (-a * (((k : ℝ)+φ)*H)) * max ‖physical‖ B) := by
  dsimp only
  have hH : 0 < period m h := mul_pos (by exact_mod_cast hm) hh
  have hb : 0 < paperBeta m h kI := mul_pos hI hH
  rw [← physical_gain_identity] at hg
  obtain ⟨_,hread,hhist⟩ := real_delay_stability hn hm _ hE hb hg hH hτ
  exact ⟨real_delay_matrix_schur hn hm _ hE hb hg hH hτ, hread, hhist,
    intersample_time_decay hn hm _ hE hb hg hH hτ⟩

end
end Joint.Frame
end CombinedSource87

/-! Source module Joint.DeadbeatMatrix -/
section CombinedSource88

/-! A single real local injection, installed in the actual frame coordinates,
for every delay of a fixed plant and sampling scheme. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Joint.Observer Article15

/-- Coefficients of the deadbeat injection in free-output coordinates. -/
def deadbeatGain (n : ℕ) (h : ℂ) (i : Fin (n+1)) : ℂ := (injection n h).coeff i

theorem deadbeatGain_free (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    free (deadbeatGain n h) = injection n h := by
  apply free_recovers
  apply mem_degreeLT.mpr
  rw [injection, Lagrange.degree_basis (node_injective hh).injOn (Finset.mem_univ _)]
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n) : (n : WithBot ℕ) < ((n+1 : ℕ) : WithBot ℕ))

/-- At real sampling intervals the injection coefficients are all real. -/
theorem deadbeatGain_real (n : ℕ) (h : ℝ) (i : Fin (n+1)) :
    deadbeatGain n (h:ℂ) i = ((injection n h).coeff i : ℝ) := by
  have he : (injection n h).map (algebraMap ℝ ℂ) = injection n (h:ℂ) := by
    simp [injection, Lagrange.basis, Polynomial.map_prod, Lagrange.basisDivisor, node]
  rw [deadbeatGain, ← he, coeff_map]
  rfl

/-- The actual observer-error matrix raised to the plant order is zero. -/
theorem deadbeat_matrix_power (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    (observerErrorMatrix h (deadbeatGain n h))^(n+1) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Fin (n+1) → ℂ := Pi.single j 1
  have H := observerErrorMatrix_power (by omega : 0<n+1) (n+1) h (deadbeatGain n h) v
  rw [deadbeatGain_free n hh] at H
  have hp := deadbeat hh (Nat.le_of_lt_succ (free_natDegree (by omega) v))
  change (Joint.Chain.errorTick h (injection n h))^[n+1] (free v) = 0 at hp
  rw [hp] at H
  rw [Matrix.zero_mulVec]
  ext i
  have he := congrArg (fun p : ℂ[X] => p.coeff i) H
  simpa only [free_coeff, coeff_zero] using he

theorem deadbeat_matrix_charpoly (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    (observerErrorMatrix h (deadbeatGain n h)).charpoly = X^(n+1) := by
  have hn : IsNilpotent (observerErrorMatrix h (deadbeatGain n h)) :=
    ⟨n+1, deadbeat_matrix_power n hh⟩
  simpa using sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero

theorem deadbeat_matrix_schur (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    SchurStable (observerErrorMatrix h (deadbeatGain n h)).charpoly := by
  rw [deadbeat_matrix_charpoly n hh]
  intro z hz
  simp only [eval_pow,eval_X] at hz
  simp [pow_eq_zero hz]

/-- One real observer gain, independent of delay, stabilizes the complete
raw sampled plant for every integer d under the physical gain threshold. -/
theorem exists_real_gain_all_grid_delays (n : ℕ) {m : ℕ} (hm : 0 < m)
    {h K kI : ℝ} (hh : 0 < h) (hI : 0 < kI)
    (hg : (2:ℝ)^((n+1)+1) < K*kI*(period m h)^((n+1)+1)) :
    ∃ L : Fin (n+1) → ℝ, ((paperObserver m h (fun i => (L i:ℂ)))^(n+1) = 0) ∧
      ∀ d : ℕ,
        let F := gridMatrix (paperObserver m h (fun i => (L i:ℂ))) m
          (paperBeta m h kI) (paperGamma (n+1) m h K) d
        SchurStable F.charpoly ∧
        ∃ C ρ : ℝ, 0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ (x : State (n+1) d) (k : ℕ) (i : Index (n+1) d),
          ‖((F^k).mulVec x) i‖ ≤ C*ρ^k*‖x‖ := by
  let t : ℝ := h/period m h
  have ht : 0<t := div_pos hh (mul_pos (by exact_mod_cast hm) hh)
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨fun i => (injection n t).coeff i, ?_⟩
  have he : (fun i : Fin (n+1) => (((injection n t).coeff i : ℝ):ℂ)) =
      deadbeatGain n (t:ℂ) := funext (fun i => (deadbeatGain_real n t i).symm)
  rw [he]
  refine ⟨deadbeat_matrix_power n hc, ?_⟩
  intro d
  exact paper_grid_stability (Nat.succ_pos n) hm hh hI hg _ (deadbeat_matrix_schur n hc) d

end Joint.Frame
end
end CombinedSource88

/-! Source module Joint.GainBoundary -/
section CombinedSource89

/-! The boundary of the all-delay gain set. A non-strict modulus comparison
retains every Schur root provided equality of the *complex* delayed values
is excluded. The zero-frame case is covered, including equal polynomial
degrees. -/

noncomputable section
namespace Joint.GainBoundary
open Polynomial Article15 C2.GeneralBoundary C2.NGamma.RootCountBridge

/-- The non-strict comparison together with the endpoint phase condition keeps
the whole homotopy free of unit-circle roots. -/
private theorem homotopy_count {D B : ℂ[X]} (ν : ℕ)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ ≤ ‖D.eval z‖)
    (hres : ∀ z : ℂ, ‖z‖ = 1 → z^ν * D.eval z ≠ B.eval z) :
    BoundaryFree D ∧ BoundaryFree (closurePolynomial D B ν) ∧
    countInside (closurePolynomial D B ν) = countInside (X^ν * D) := by
  let H : ℂ[X] := X^ν * D
  have hD : BoundaryFree D := by
    intro z hz h
    have hh := hg z hz
    rw [h, norm_zero] at hh
    have hzB : B.eval z = 0 := norm_le_zero_iff.mp hh
    exact hres z hz (by rw [h,hzB,mul_zero])
  have hzero : gainPolynomial H (-B) 0 = H := by simp [gainPolynomial]
  have hone : gainPolynomial H (-B) 1 = closurePolynomial D B ν := by
    simp [gainPolynomial,H,closurePolynomial,sub_eq_add_neg]
  have hF (k : ℝ) (hk : k ∈ Set.Icc (0:ℝ) 1) : BoundaryFree (gainPolynomial H (-B) k) := by
    intro z hz h
    have e : z^ν * D.eval z = (k:ℂ) * B.eval z := by
      apply sub_eq_zero.mp
      simpa [gainPolynomial,H,sub_eq_add_neg] using h
    rcases lt_or_eq_of_le hk.2 with hk1 | rfl
    · have hp : 0 < ‖D.eval z‖ := norm_pos_iff.mpr (hD z hz)
      have en := congrArg norm e
      simp only [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hk.1] at en
      exact (lt_irrefl _)
        ((mul_le_mul_of_nonneg_left (hg z hz) hk.1).trans_lt
          (mul_lt_of_lt_one_left hp hk1) |>.trans_eq en)
    · apply hres z hz
      simpa using e
  have hc := count_constant_on_preconnected H (-B) isPreconnected_Icc hF
    (Set.right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
    (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  have hF1 := hF 1 (by simp)
  rw [hone] at hF1
  rw [hone,hzero] at hc
  exact ⟨hD,hF1,hc⟩

/-- Weak boundary comparison for the uncancelled delayed characteristic polynomial.
This includes instantaneous closure even when numerator and denominator have the
same degree. -/
theorem closure_schur_iff_nonresonant {D B : ℂ[X]} (hD : SchurStable D)
    (hdeg : B.natDegree ≤ D.natDegree)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ ≤ ‖D.eval z‖) (ν : ℕ) :
    SchurStable (closurePolynomial D B ν) ↔
      ∀ z : ℂ, ‖z‖ = 1 → z^ν * D.eval z ≠ B.eval z := by
  constructor
  · intro hs z hz he
    exact boundaryFree_of_schur hs z hz (by simp [closurePolynomial, he])
  intro hres
  obtain ⟨hDfree,hF,hc⟩ := homotopy_count ν hg hres
  have hH := schur_X_pow_mul hD ν
  rw [(schur_iff_insideCount_degree (boundaryFree_of_schur hH)).mp hH] at hc
  have hn := boundaryFree_ne_zero hDfree
  have hd : (closurePolynomial D B ν).natDegree ≤ (X^ν*D).natDegree := by
    apply (natDegree_sub_le ..).trans (max_le le_rfl ?_)
    rw [natDegree_X_pow_mul ν hn]
    omega
  have hp := count_partition _ (boundaryFree_roots hF)
  apply (schur_iff_insideCount_degree hF).2
  omega

/-- Conversely, stability at just one positive delay and weak boundary
dominance force all roots of the exposed denominator to be Schur. -/
theorem denominator_schur_of_closure {D B : ℂ[X]} {ν : ℕ} (hν : 0 < ν)
    (hdeg : B.natDegree ≤ D.natDegree)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ ≤ ‖D.eval z‖)
    (hs : SchurStable (closurePolynomial D B ν)) : SchurStable D := by
  have hres : ∀ z : ℂ, ‖z‖ = 1 → z^ν * D.eval z ≠ B.eval z := by
    intro z hz he
    exact boundaryFree_of_schur hs z hz (by simp [closurePolynomial,he])
  obtain ⟨hD,hF,hc⟩ := homotopy_count ν hg hres
  have hD0 := boundaryFree_ne_zero hD
  have hd : B.natDegree < (X^ν * D).natDegree := by
    rw [natDegree_X_pow_mul ν hD0]
    omega
  have hH : BoundaryFree (X^ν*D) := by
    intro z hz
    have hz0 : z ≠ 0 := by intro e; simp [e] at hz
    simpa using mul_ne_zero (pow_ne_zero ν hz0) (hD z hz)
  have he := (schur_iff_insideCount_degree hF).mp hs
  rw [closurePolynomial,natDegree_sub_eq_left_of_natDegree_lt hd] at he
  have hsc : SchurStable (X^ν*D) := (schur_iff_insideCount_degree hH).2 (hc.symm.trans he)
  intro z hz
  exact hsc z (by simp [hz])

/-- Clearing conjugation on the unit circle produces one ordinary polynomial
whose roots contain all possible gain contacts. -/
def contactPolynomial (D B : ℂ[X]) : ℂ[X] :=
  let L := max D.natDegree B.natDegree
  D * (D.map (starRingEnd ℂ)).reflect L - B * (B.map (starRingEnd ℂ)).reflect L

private theorem eval_adjoint {p : ℂ[X]} {L : ℕ} (hp : p.natDegree ≤ L)
    {z : ℂ} (hz : ‖z‖=1) :
    ((p.map (starRingEnd ℂ)).reflect L).eval z = z^L * star (p.eval z) := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hn)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ L (p.map (starRingEnd ℂ))
    (natDegree_map_le.trans hp)
  simp only [invOf_eq_inv, inv_inv, inv_pow] at he
  change _ * (z^L)⁻¹ = (p.map (starRingEnd ℂ)).eval z⁻¹ at he
  rw [eval_map,Complex.inv_eq_conj hz] at he
  change _ = p.eval₂ (starRingEnd ℂ) ((starRingEnd ℂ) z) at he
  rw [eval₂_at_apply] at he
  change _ = star (p.eval z) at he
  rw [← he]
  field_simp
  rfl

theorem contactPolynomial_eval (D B : ℂ[X]) {z : ℂ} (hz : ‖z‖=1) :
    (contactPolynomial D B).eval z =
      z^(max D.natDegree B.natDegree) *
      ((‖D.eval z‖^2 - ‖B.eval z‖^2 : ℝ) : ℂ) := by
  simp only [contactPolynomial,eval_sub,eval_mul,
    eval_adjoint (le_max_left _ _) hz,eval_adjoint (le_max_right _ _) hz,
    Complex.ofReal_sub]
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.mul_conj]
  change _ = _ * (_ * star _ - _ * star _)
  ring

/-- All potential contacts at a given gain belong to a finite set as soon
as one tested frequency, for instance the DC point, has unequal magnitudes. -/
theorem finite_contacts {D B : ℂ[X]} (hdc : ‖D.eval 1‖ ≠ ‖B.eval 1‖) :
    {z : ℂ | ‖z‖=1 ∧ ‖D.eval z‖=‖B.eval z‖}.Finite := by
  have hn : contactPolynomial D B ≠ 0 := by
    intro he
    have hh := contactPolynomial_eval D B (z:=1) (by simp)
    rw [he,eval_zero,one_pow,one_mul] at hh
    have hs : (0:ℝ) = ‖D.eval 1‖^2-‖B.eval 1‖^2 := by exact_mod_cast hh
    apply hdc
    nlinarith [norm_nonneg (D.eval 1),norm_nonneg (B.eval 1)]
  apply (finite_setOf_isRoot hn).subset
  intro z hz
  change (contactPolynomial D B).eval z = 0
  rw [contactPolynomial_eval D B hz.1,hz.2,sub_self,Complex.ofReal_zero,mul_zero]

/-- At each chain phase the returned DC gain is exactly one half. In particular
the polynomial used to find possible resonances never vanishes identically. -/
theorem chain_finite_contacts (n : ℕ) {q : ℝ} (hq : 0<q) (θ : ℝ) :
    let D := (Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)
    let B := C (q:ℂ) * X * (Joint.Phase.zNumerator n θ).map (algebraMap ℝ ℂ)
    {z : ℂ | ‖z‖=1 ∧ ‖D.eval z‖=‖B.eval z‖}.Finite := by
  apply finite_contacts
  have hN : ((Joint.Phase.zNumerator n θ).map (algebraMap ℝ ℂ)).eval 1 = 1 := by
    rw [eval_map, Joint.Phase.eval_zNumerator _ _ one_ne_zero]
    simp only [one_pow,one_mul,inv_one,Joint.Phase.atPhase]
    simp [Joint.Phase.eval_one]
  have hD : ((Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)).eval 1 = 2*(q:ℂ) := by
    simp [Joint.Phase.zDen]
  rw [hD,eval_mul,eval_mul,eval_X,eval_C,hN,mul_one,mul_one,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hq]
  norm_num
  linarith

open Filter

/-- A proper uncancelled delayed scalar characteristic is Schur for each
admissible integer delay exactly under open Schur stability, weak unit-circle
dominance, and absence of integer phase resonances. The finite prefix of
admissible delays can vary with the measurement phase. -/
theorem delays_schur_iff {D B : ℂ[X]} (hD : D ≠ 0) (hdeg : B.natDegree ≤ D.natDegree)
    (S : Set ℕ) (hS : ∀ᶠ ν in atTop, ν ∈ S) :
    (∀ ν ∈ S, SchurStable (closurePolynomial D B ν)) ↔
      SchurStable D ∧ (∀ z : ℂ, ‖z‖=1 → ‖B.eval z‖≤‖D.eval z‖) ∧
        ∀ ν ∈ S, ∀ z : ℂ, ‖z‖=1 → z^ν * D.eval z ≠ B.eval z := by
  constructor
  · intro hs
    have hg := Joint.GainConverse.boundary_dominance D B hD hdeg (hS.mono hs)
    obtain ⟨ν,hν,hνS⟩ := ((eventually_gt_atTop 0).and hS).exists
    have ho := denominator_schur_of_closure hν hdeg hg (hs ν hνS)
    exact ⟨ho,hg, fun ν hν => (closure_schur_iff_nonresonant ho hdeg hg ν).1 (hs ν hν)⟩
  · rintro ⟨ho,hg,hr⟩ ν hν
    exact (closure_schur_iff_nonresonant ho hdeg hg ν).2 (hr ν hν)

/-- Exact all-delay criterion for the characteristic polynomial of a held
integrator chain, in the unnormalised coordinates of the preprint. -/
theorem chain_phase_all_delay_iff (n : ℕ) {q : ℝ} (hq : 0<q) (θ : ℝ)
    (S : Set ℕ) (hS : ∀ᶠ ν in atTop, ν ∈ S) :
    let D := (Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)
    let B := C (q:ℂ) * X * (Joint.Phase.zNumerator n θ).map (algebraMap ℝ ℂ)
    (∀ ν ∈ S, SchurStable (Joint.Chain.chainClosed n ν θ q)) ↔
      SchurStable D ∧ (∀ z : ℂ, ‖z‖=1 → ‖B.eval z‖≤‖D.eval z‖) ∧
        ∀ ν ∈ S, ∀ z : ℂ, ‖z‖=1 → z^ν * D.eval z ≠ B.eval z := by
  apply delays_schur_iff
  · intro he
    have hD : ((Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)).eval 1 = 2*(q:ℂ) := by
      simp [Joint.Phase.zDen]
    rw [he,eval_zero] at hD
    have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    exact (mul_ne_zero (by norm_num) hqC) hD.symm
  · have hb := (natDegree_map_le (f:=algebraMap ℝ ℂ) (p:=Joint.Phase.zNumerator n θ)).trans
        (Joint.Chain.zNum_degree n θ)
    have htop : n+1 ≤ ((Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)).natDegree := by
      rw [← Joint.Chain.openMonic_degree n hq]
      apply natDegree_C_mul_le
    exact (natDegree_mul_le ..).trans
      ((Nat.add_le_add (by simpa using (natDegree_C_mul_le (q:ℂ) (X : ℂ[X]))) hb).trans
        (by omega))
  · exact hS

/-- The nonresonance check is membership in the orbit of each contact
frequency, and is automatic at every other frequency. -/
theorem nonresonant_iff_contact_orbit {D B : ℂ[X]} (hD : SchurStable D) (S : Set ℕ) :
    (∀ ν ∈ S, ∀ z : ℂ, ‖z‖=1 → z^ν * D.eval z ≠ B.eval z) ↔
      ∀ z ∈ {z : ℂ | ‖z‖=1 ∧ ‖D.eval z‖=‖B.eval z‖},
        B.eval z / D.eval z ∉ (fun ν : ℕ => z^ν) '' S := by
  constructor
  · intro hn z hz he
    obtain ⟨ν,hν,hpow⟩ := he
    exact hn ν hν z hz.1 ((eq_div_iff (boundaryFree_of_schur hD z hz.1)).mp hpow)
  · intro hn ν hν z hz he
    have hc := congrArg norm he
    simp only [norm_mul,norm_pow,hz,one_pow,one_mul] at hc
    exact hn z ⟨hz,hc⟩ ⟨ν,hν,(eq_div_iff (boundaryFree_of_schur hD z hz)).2 he⟩

/-- At a torsion contact, a tail of admissible delays already visits every
power. Testing the first t residues is sufficient. -/
theorem torsion_contact_orbit {z w : ℂ} {t : ℕ} (ht : 0<t) (htz : z^t=1)
    (S : Set ℕ) (hS : ∀ᶠ ν in atTop, ν ∈ S) :
    w ∈ (fun ν : ℕ => z^ν) '' S ↔ ∃ k < t, z^k=w := by
  constructor
  · rintro ⟨ν,hν,rfl⟩
    refine ⟨ν%t,Nat.mod_lt _ ht,?_⟩
    change z^(ν%t) = z^ν
    conv_rhs => rw [← Nat.mod_add_div ν t,pow_add,pow_mul,htz,one_pow,mul_one]
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hS
    refine ⟨k+t*N,hN _ (by nlinarith),?_⟩
    change z^(k+t*N)=z^k
    rw [pow_add,pow_mul,htz,one_pow,mul_one]

/-- At an infinite-order contact, a resonance can occur at at most one delay. -/
theorem nontorsion_contact_unique {z w : ℂ} (hz : z ≠ 0)
    (ht : ∀ t : ℕ, 0<t → z^t ≠ 1) {i j : ℕ} (hi : z^i=w) (hj : z^j=w) :
    i=j := by
  have aux {a b : ℕ} (hab : a<b) (he : z^a=z^b) : False := by
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hab.le
    have hp : 0<c := by omega
    rw [hc,pow_add] at he
    apply ht c hp
    apply mul_left_cancel₀ (pow_ne_zero a hz)
    simpa using he.symm
  rcases lt_trichotomy i j with h|h|h
  · exact (aux h (hi.trans hj.symm)).elim
  · exact h
  · exact (aux h (hj.trans hi.symm)).elim

end Joint.GainBoundary
end
end CombinedSource89

/-! Source module Joint.GainCosine -/
section CombinedSource90

/-! Polynomial frequency coordinate x = Re(s) of the physical synchronized
gain test. The two components of a unit phasor power follow a Chebyshev
recurrence that extends through x = ±1 without division by Im(s). -/
noncomputable section
namespace Joint.GainCosine
open Polynomial Joint.Phase

def basisPair {R : Type*} [CommRing R] : ℕ → R[X] × R[X]
  | 0 => (1,0)
  | j+1 => let (u,v) := basisPair j
           (X*u - (1-X^2)*v,u+X*v)

private theorem unit_y {s : ℂ} (hs : ‖s‖=1) : 1 - s.re^2 = s.im^2 := by
  have hh : s.re*s.re+s.im*s.im=1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hs]; norm_num
  nlinarith

theorem basisPair_eval {s : ℂ} (hs : ‖s‖=1) (j : ℕ) :
    (basisPair (R:=ℝ) j).1.eval s.re = (s^j).re ∧
    s.im*(basisPair (R:=ℝ) j).2.eval s.re = (s^j).im := by
  induction j with
  | zero => simp [basisPair]
  | succ j ih =>
    simp only [basisPair, eval_sub, eval_mul, eval_X, Polynomial.eval_one, eval_pow, eval_add,
      ih.1, pow_succ, Complex.mul_re, Complex.mul_im, unit_y hs, ← ih.2]
    constructor
    · linear_combination -(basisPair (R:=ℝ) j).2.eval s.re * (unit_y hs)
    · ring

def realPart {R : Type*} [CommRing R] (p : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (p.natDegree+1), C (p.coeff j) * (basisPair j).1

def imagFactor {R : Type*} [CommRing R] (p : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (p.natDegree+1), C (p.coeff j) * (basisPair j).2

def squaredModulus {R : Type*} [CommRing R] (p : R[X]) : R[X] :=
  (realPart p)^2 + (1-X^2)*(imagFactor p)^2

theorem realPart_eval {s : ℂ} (hs : ‖s‖=1) (p : ℝ[X]) :
    (realPart p).eval s.re = (p.eval₂ (algebraMap ℝ ℂ) s).re := by
  unfold realPart
  rw [eval_finset_sum, eval₂_eq_sum_range, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Complex.mul_re, (basisPair_eval hs j).1]

theorem imagFactor_eval {s : ℂ} (hs : ‖s‖=1) (p : ℝ[X]) :
    s.im*(imagFactor p).eval s.re = (p.eval₂ (algebraMap ℝ ℂ) s).im := by
  unfold imagFactor
  rw [eval_finset_sum, Finset.mul_sum, eval₂_eq_sum_range, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Complex.mul_im, ← (basisPair_eval hs j).2]
  ring

theorem squaredModulus_eval {s : ℂ} (hs : ‖s‖=1) (p : ℝ[X]) :
    (squaredModulus p).eval s.re = Complex.normSq (p.eval₂ (algebraMap ℝ ℂ) s) := by
  simp only [squaredModulus, eval_add, eval_pow, eval_mul, eval_sub, eval_X, Polynomial.eval_one,
    realPart_eval hs, unit_y hs, Complex.normSq_apply, ← imagFactor_eval hs]
  ring

def cosineC (n : ℕ) (θ : ℝ) : ℝ[X] := 4 - squaredModulus (numerator n θ)
def cosineR (a : ℕ) : ℝ[X] := realPart ((1-X)^a)
def cosinePower (a : ℕ) : ℝ[X] := (2-2*X)^a

def G (n : ℕ) (θ : ℝ) : (ℝ[X])[X] :=
  (cosineC n θ).map C * C (X^2) + (cosineR (n+1)).map C * C (4*X) + (cosinePower (n+1)).map C

theorem cosineR_eval {s : ℂ} (hs : ‖s‖=1) (a : ℕ) :
    (cosineR a).eval s.re = ((1-s)^a).re := by
  simp [cosineR, realPart_eval hs]

theorem cosinePower_eval {s : ℂ} (hs : ‖s‖=1) (a : ℕ) :
    (cosinePower a).eval s.re = Complex.normSq ((1-s)^a) := by
  rw [map_pow]
  simp only [cosinePower, eval_pow, eval_sub, eval_mul, eval_X, eval_ofNat]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
  nlinarith [unit_y hs]

theorem cosineC_eval {s : ℂ} (hs : ‖s‖=1) (n : ℕ) (θ : ℝ) :
    (cosineC n θ).eval s.re = 4 - Complex.normSq (atPhase n θ s) := by
  simp [cosineC, squaredModulus_eval hs, atPhase]

theorem mapped_constant (p : ℝ[X]) (q : ℝ) :
    (p.map (C : ℝ →+* ℝ[X])).map (evalRingHom q) = p := by
  rw [map_map]
  have h : (evalRingHom q).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by ext a; simp
  rw [h,map_id]

theorem G_value (n : ℕ) (θ q x : ℝ) :
    ((G n θ).map (evalRingHom q)).eval x =
      (cosineC n θ).eval x*q^2 + 4*(cosineR (n+1)).eval x*q + (cosinePower (n+1)).eval x := by
  simp [G, Polynomial.map_add, Polynomial.map_mul, mapped_constant]
  ring

/-- The concrete frequency polynomial specializes to the exact physical gap. -/
theorem G_frequency {s : ℂ} (hs : ‖s‖=1) (n : ℕ) (θ q : ℝ) :
    ((G n θ).map (evalRingHom q)).eval s.re =
      ‖den n q s‖^2 - ‖(q:ℂ)*atPhase n θ s‖^2 := by
  rw [G_value, cosineC_eval hs,cosineR_eval hs,cosinePower_eval hs]
  have hco : 2*(q:ℂ) = ((2*q:ℝ):ℂ) := by push_cast; rfl
  simp only [den, hco, Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    sub_zero, map_mul]
  ring

theorem G_at_one (n : ℕ) (θ q : ℝ) :
    ((G n θ).map (evalRingHom q)).eval 1 = 3*q^2 := by
  have hh := G_frequency (s:=1) (by simp) n θ q
  have hA : atPhase n θ 1 = 1 := by
    simp [atPhase, eval₂_at_apply, eval_one]
  calc
    _ = _ := hh
    _ = _ := by simp [den,hA,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]; ring

theorem exists_unit_with_re {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    ∃ s : ℂ, ‖s‖=1 ∧ s.re=x := by
  refine ⟨⟨x,Real.sqrt (1-x^2)⟩, ?_, rfl⟩
  have hx : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1-x)]
  have he : ‖(⟨x,Real.sqrt (1-x^2)⟩:ℂ)‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp; nlinarith [Real.sq_sqrt hx]
  nlinarith [norm_nonneg (⟨x,Real.sqrt (1-x^2)⟩:ℂ)]

theorem cosineC_ge_three (n : ℕ) {θ x : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hl : -1 ≤ x) (hu : x ≤ 1) : 3 ≤ (cosineC n θ).eval x := by
  obtain ⟨s,hs,rfl⟩ := exists_unit_with_re hl hu
  rw [cosineC_eval hs, ← Complex.sq_norm]
  have h := atPhase_norm_le n hθ hθ' hs.le
  nlinarith [norm_nonneg (atPhase n θ s)]

theorem G_at_neg_one_pos {n : ℕ} {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hq : 0 < q) : 0 < ((G n θ).map (evalRingHom q)).eval (-1) := by
  rw [G_value]
  have hC := cosineC_ge_three n hθ hθ' (x:=-1) (by norm_num) (by norm_num)
  have hr := cosineR_eval (s:= -1) (by simp) (n+1)
  have hr' : (cosineR (n+1)).eval (-1) = (2:ℝ)^(n+1) := by
    have he : (((2:ℝ)^(n+1):ℝ):ℂ) = (2:ℂ)^(n+1) := by norm_cast
    calc
      _ = ((2:ℂ)^(n+1)).re := by simpa [show (1:ℂ)- -1 = 2 by norm_num] using hr
      _ = _ := by rw [← he,Complex.ofReal_re]
  rw [hr']
  have hpower : (cosinePower (n+1)).eval (-1) = (4:ℝ)^(n+1) := by norm_num [cosinePower]
  rw [hpower]
  positivity

theorem weak_unit_iff (n : ℕ) (θ q : ℝ) :
    (∀ s : ℂ, ‖s‖=1 → ‖(q:ℂ)*atPhase n θ s‖ ≤ ‖den n q s‖) ↔
      ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ ((G n θ).map (evalRingHom q)).eval x := by
  constructor
  · intro h x hx
    obtain ⟨s,hs,rfl⟩ := exists_unit_with_re hx.1 hx.2
    rw [G_frequency hs]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h s hs) 2)
  · intro h s hs
    have habs : |s.re| ≤ 1 := (Complex.abs_re_le_norm s).trans hs.le
    have hw := h s.re (abs_le.mp habs)
    rw [G_frequency hs] at hw
    nlinarith [norm_nonneg ((q:ℂ)*atPhase n θ s),norm_nonneg (den n q s)]

end Joint.GainCosine
end
end CombinedSource90

/-! Source module Joint.GainRational -/
section CombinedSource91

/-! The exact gap at a rational measurement phase has rational coefficients
in both frequency and gain. All coordinate changes commute with the real
embedding. -/
noncomputable section
namespace Joint.GainRational
open Polynomial Joint.GainCosine

def numerator : ℕ → ℚ → ℚ[X]
  | 0, _ => 1
  | n+1, θ =>
    let p := numerator n θ
    C ((n:ℚ)+1)⁻¹ *
      (X*p.derivative + C θ*p + X*(C ((n:ℚ)+1-θ)*p-X*p.derivative))

theorem numerator_real (n : ℕ) (θ : ℚ) :
    (numerator n θ).map (algebraMap ℚ ℝ) = Joint.Phase.numerator n (θ:ℝ) := by
  induction n with
  | zero => simp [numerator,Joint.Phase.numerator]
  | succ n ih =>
    simp only [numerator,Joint.Phase.numerator,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,←derivative_map,ih]
    simp

private theorem basisPair_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    ((basisPair (R:=R) n).1.map f, (basisPair (R:=R) n).2.map f) = basisPair n := by
  induction n with
  | zero => simp [basisPair]
  | succ n ih =>
    have hre := congrArg Prod.fst ih
    have him := congrArg Prod.snd ih
    dsimp only at hre him
    simp [basisPair,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_add,hre,him]

theorem realPart_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : R[X]) :
    (Joint.GainCosine.realPart p).map f = Joint.GainCosine.realPart (p.map f) := by
  simp only [Joint.GainCosine.realPart,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    coeff_map,natDegree_map_eq_of_injective hf]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (basisPair (R:=R) i).1.map f = (basisPair (R:=S) i).1 from congrArg Prod.fst (basisPair_map f i)]

theorem imagFactor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : R[X]) :
    (imagFactor p).map f = imagFactor (p.map f) := by
  simp only [imagFactor,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    coeff_map,natDegree_map_eq_of_injective hf]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (basisPair (R:=R) i).2.map f = (basisPair (R:=S) i).2 from congrArg Prod.snd (basisPair_map f i)]

theorem squaredModulus_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : R[X]) :
    (squaredModulus p).map f = squaredModulus (p.map f) := by
  simp [squaredModulus,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_sub,realPart_map f hf,imagFactor_map f hf]

def cRat (n : ℕ) (θ : ℚ) : ℚ[X] := 4-squaredModulus (numerator n θ)
def rRat (a : ℕ) : ℚ[X] := Joint.GainCosine.realPart ((1-X)^a)
def bRat (a : ℕ) : ℚ[X] := (2-2*X)^a

theorem cRat_real (n : ℕ) (θ : ℚ) :
    (cRat n θ).map (algebraMap ℚ ℝ) = cosineC n (θ:ℝ) := by
  simp [cRat,cosineC,Polynomial.map_sub,squaredModulus_map _ (algebraMap ℚ ℝ).injective,numerator_real]

theorem rRat_real (a : ℕ) : (rRat a).map (algebraMap ℚ ℝ) = cosineR a := by
  simp [rRat,cosineR,realPart_map _ (algebraMap ℚ ℝ).injective,Polynomial.map_pow,Polynomial.map_sub]

theorem bRat_real (a : ℕ) : (bRat a).map (algebraMap ℚ ℝ) = cosinePower a := by
  simp [bRat,cosinePower,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul]

/-- Frequency is the outer polynomial variable and gain is the inner one. -/
def rationalGap (n : ℕ) (θ : ℚ) : (ℚ[X])[X] :=
  (cRat n θ).map C * C (X^2) + (rRat (n+1)).map C * C (4*X) + (bRat (n+1)).map C

theorem rationalGap_real (n : ℕ) (θ : ℚ) :
    (rationalGap n θ).map (mapRingHom (algebraMap ℚ ℝ)) = G n (θ:ℝ) := by
  let f := algebraMap ℚ ℝ
  have hh (p : ℚ[X]) :
      (p.map (C : ℚ →+* ℚ[X])).map (mapRingHom f) =
        (p.map f).map (C : ℝ →+* ℝ[X]) := by
    rw [map_map,map_map,mapRingHom_comp_C]
  unfold rationalGap G
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,coe_mapRingHom,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat]
  change _ = _
  rw [hh,hh,hh,cRat_real,rRat_real,bRat_real]

end Joint.GainRational
end
end CombinedSource91

/-! Source module Joint.GainPrimitiveAbstract -/
section CombinedSource92

/-! Primitivity and discriminant for a gap quadratic in the gain variable.
The coefficient ring may itself be a polynomial ring in the frequency. -/
noncomputable section
namespace Joint.GainPrimitiveAbstract
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

def gainQuad (a b c : R) : R[X] := C a*X^2 + C b*X + C c

omit [IsDomain R] in
theorem gainQuad_coeffs (a b c : R) :
    (gainQuad a b c).coeff 2 = a ∧ (gainQuad a b c).coeff 1 = b ∧
      (gainQuad a b c).coeff 0 = c := by
  simp [gainQuad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

private theorem degree_quad_le (a b c : R) : (gainQuad a b c).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le ..).trans (by simp)
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · simp

omit [IsDomain R] in
theorem primitive_of_relPrime {a b c : R} (h : IsRelPrime a c) :
    (gainQuad a b c).IsPrimitive := by
  intro r hr
  have hh := (C_dvd_iff_dvd_coeff r _).mp hr
  obtain ⟨h₂,_,h₀⟩ := gainQuad_coeffs a b c
  exact h (by simpa only [h₂] using hh 2) (by simpa only [h₀] using hh 0)

/-- A primitive quadratic whose discriminant is nonzero has no repeated
irreducible factor, including factors coming from the coefficient ring. -/
theorem squarefree_of_primitive_quadratic {a b c : R} (hp : (gainQuad a b c).IsPrimitive)
    (hdisc : b^2 - 4*a*c ≠ 0) : Squarefree (gainQuad a b c) := by
  rintro f ⟨g,he⟩
  have hfn : f ≠ 0 := by intro hf; rw [hf,zero_mul,zero_mul] at he; exact hp.ne_zero he
  have hgn : g ≠ 0 := by intro hg; rw [hg,mul_zero] at he; exact hp.ne_zero he
  by_cases hf : f.natDegree = 0
  · have hfc := eq_C_of_natDegree_eq_zero hf
    apply hfc ▸ isUnit_C.mpr
    apply hp
    refine ⟨f*g,?_⟩
    rw [← hfc,he,mul_assoc]
  have hd := degree_quad_le a b c
  rw [he,natDegree_mul (mul_ne_zero hfn hfn) hgn,natDegree_mul hfn hfn] at hd
  obtain ⟨s,t,hf'⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega : f.natDegree ≤ 1)
  have hg' := eq_C_of_natDegree_eq_zero (by omega : g.natDegree=0)
  let u := g.coeff 0
  have ha : gainQuad a b c = gainQuad (s^2*u) (2*s*t*u) (t^2*u) := by
    calc
      _ = (C s*X+C t)*(C s*X+C t)*C u := by rw [he,hf']; change _ = _ * C (g.coeff 0); rw [←hg']
      _ = _ := by simp only [gainQuad, map_pow, map_mul, map_ofNat]; ring
  have hc := gainQuad_coeffs a b c
  have hq := gainQuad_coeffs (s^2*u) (2*s*t*u) (t^2*u)
  have ha₂ := congrArg (fun v : R[X] => v.coeff 2) ha
  have ha₁ := congrArg (fun v : R[X] => v.coeff 1) ha
  have ha₀ := congrArg (fun v : R[X] => v.coeff 0) ha
  simp only [hc.1,hc.2.1,hc.2.2,hq.1,hq.2.1,hq.2.2] at ha₂ ha₁ ha₀
  exfalso
  apply hdisc
  rw [ha₂,ha₁,ha₀]
  ring

end Joint.GainPrimitiveAbstract
end
end CombinedSource92

/-! Source module Joint.GainContent -/
section CombinedSource93
/-! Divisibility at DC and at zero gain excludes nontrivial coefficient content
in either ordering of the frequency and gain variables. -/
noncomputable section
namespace Joint.GainContent
open Polynomial
variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
private theorem unscale {u : F} (hu : u ≠ 0) (p : F[X]) :
    C u * p ∣ p := by
  refine ⟨C u⁻¹, ?_⟩
  rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hu, map_one,one_mul]

omit [CharZero F] in
private theorem unit_or_prime_dvd {p t : F[X]} (hp : Prime p) {n : ℕ} (ht : t ∣ p^n) :
    IsUnit t ∨ p ∣ t := by
  obtain ⟨i,_,h⟩ := (dvd_prime_pow hp n).mp ht
  cases i with
  | zero => left; simpa using h
  | succ i => right; exact (dvd_pow_self p (Nat.succ_ne_zero i)).trans h.symm.dvd

theorem primitive_in_gain (n : ℕ) {c : F[X]} (hc : c.eval 1 ≠ 0) (b : F[X]) :
    (Joint.GainPrimitiveAbstract.gainQuad c b ((2-2*X)^n)).IsPrimitive := by
  apply Joint.GainPrimitiveAbstract.primitive_of_relPrime
  intro t ht hd
  have he : (2 - 2*X : F[X])^n = C ((-2:F)^n) * (X-C 1)^n := by
    rw [map_pow,←mul_pow]
    congr 1
    simp only [map_neg, map_ofNat,map_one]
    ring
  rw [he] at hd
  rcases unit_or_prime_dvd (prime_X_sub_C (1:F))
    (hd.trans (unscale (pow_ne_zero n (by norm_num : (-2:F)≠0)) _)) with h | h
  · exact h
  · exact False.elim (hc (dvd_iff_isRoot.mp (h.trans ht)))

theorem primitive_in_frequency {G : (F[X])[X]} (hDC : G.eval 1 = C (3:F)*X^2)
    (hzero : G.map (evalRingHom 0) ≠ 0) : G.IsPrimitive := by
  rintro t ⟨f,hf⟩
  have hev := congrArg (fun p : (F[X])[X] => p.eval 1) hf
  simp only [hDC,eval_mul,eval_C] at hev
  have hd : t ∣ (X:F[X])^2 := (show t ∣ C (3:F)*X^2 from ⟨_,hev⟩).trans (unscale (by norm_num) _)
  rcases unit_or_prime_dvd (prime_X : Prime (X:F[X])) hd with h | h
  · exact h
  · have ht : t.eval 0 = 0 := by
      obtain ⟨v,hv⟩ := h
      simp [hv]
    apply False.elim (hzero ?_)
    rw [hf,Polynomial.map_mul,map_C]
    simp [ht]

end Joint.GainContent
end
end CombinedSource93

/-! Source module Joint.GainPhysical -/
section CombinedSource94

/-! Exact phase reduction for the physical synchronized integrator chain.
This is an equivalence for every positive gain. The observer remains fixed
and no conservative high-gain hypothesis is used. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Article15 Joint.Chain

private theorem schur_remove {P Q : ℂ[X]} (hp : SchurStable P) :
    SchurStable (P*Q) ↔ SchurStable Q := by
  constructor
  · intro hs z hz
    exact hs z (by simp [hz])
  · intro hq z hz
    rw [eval_mul] at hz
    exact (mul_eq_zero.mp hz).elim (hp z) (hq z)

private theorem constant_remove {c : ℂ} (hc : c ≠ 0) (Q : ℂ[X]) :
    SchurStable (Polynomial.C c*Q) ↔ SchurStable Q :=
  schur_remove (fun _ hz => (hc ((eval_C ..).symm.trans hz)).elim)

private theorem schur_Xpow (s : ℕ) : SchurStable (X^s : ℂ[X]) := by
  intro z hz
  simp only [eval_pow,eval_X] at hz
  by_contra! h
  have hn : z ≠ 0 := by intro e; rw [e,norm_zero] at h; linarith
  exact pow_ne_zero s hn hz

private theorem parameters_ok {β γ : ℝ} (hb : 0 < β) (hq : 0 < β*γ) :
    (β:ℂ) ≠ 0 ∧ 1+2*(β:ℂ)*(γ:ℂ) ≠ 0 ∧ normalizer (β*γ) ≠ 0 := by
  have hh : 1+2*β*γ ≠ 0 := by nlinarith
  have he : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0 := by exact_mod_cast hh
  refine ⟨by exact_mod_cast hb.ne',he,?_⟩
  apply inv_ne_zero
  push_cast
  rwa [← mul_assoc]

/-- At every positive physical delay remove only the Schur error factor,
the surplus zero poles and the nonzero normalization. -/
theorem positive_grid_delay_iff {n d m : ℕ} (hn : 0<n) (hd : 0<d) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hb : 0<β) (hq : 0<β*γ) :
    SchurStable (rawMatrix d E m β γ).charpoly ↔
      SchurStable (chainClosed n (rawFrames m d) ((rawPhase m d:ℝ)/m) (β*γ)) := by
  obtain ⟨hbc,he,hc⟩ := parameters_ok hb hq
  rw [raw_physical_characteristic hn hd hm E hbc he,mul_assoc,
    schur_remove (schur_error_power E hE hm),schur_remove (schur_Xpow _),normalizedClosed,
    constant_remove hc]

/-- At any held-output phase, including a real unsampled phase, the retained
physical realization and its scalar closed polynomial have equivalent
Schur stability when the fast observer is Schur. -/
theorem retained_delay_iff {n m ν : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ θ : ℝ} (hb : 0<β) (hq : 0<β*γ) (h0 : ν=0 → θ=0) :
    SchurStable (matrix ν E m β γ θ).charpoly ↔ SchurStable (chainClosed n ν θ (β*γ)) := by
  obtain ⟨hbc,he,hc⟩ := parameters_ok hb hq
  rw [retained_physical_characteristic hn E hbc he h0,
    schur_remove (schur_error_power E hE hm),normalizedClosed,constant_remove hc]

/-- The immediate physical sample demands the phase-zero test at lag zero. -/
theorem zero_grid_delay_iff {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hb : 0<β) (hq : 0<β*γ) :
    SchurStable (gridMatrix E m β γ 0).charpoly ↔ SchurStable (chainClosed n 0 0 (β*γ)) := by
  exact retained_delay_iff hn hm E hE hb hq (fun _ => rfl)

/-- Exact gain reduction for every physical delay on the chosen grid. Each
strictly positive whole-frame lag occurs at every phase, including phase
zero. Only phase zero occurs at lag zero. -/
theorem all_grid_delays_iff {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hb : 0<β) (hq : 0<β*γ) :
    (∀ d, SchurStable (gridMatrix E m β γ d).charpoly) ↔
      SchurStable (chainClosed n 0 0 (β*γ)) ∧ ∀ j : Fin m, ∀ k : ℕ,
      SchurStable (chainClosed n (k+1) ((j.val:ℝ)/m) (β*γ)) := by
  constructor
  · intro h
    refine ⟨(zero_grid_delay_iff hn hm E hE hb hq).mp (h 0),?_⟩
    intro j k
    obtain ⟨hd,hν,hj⟩ := raw_fixed_phase_indices j.isLt k
    have hu := h (m*(k+1)-j.val)
    have hraw : SchurStable (rawMatrix (m*(k+1)-j.val) E m β γ).charpoly := by
      generalize hNat : m*(k+1)-j.val = d at *
      cases d with
      | zero => omega
      | succ d => exact hu
    have hs := (positive_grid_delay_iff hn hd hm E hE hb hq).mp hraw
    rwa [hν,hj] at hs
  · rintro ⟨hzero,h⟩ d
    cases d with
    | zero => exact (zero_grid_delay_iff hn hm E hE hb hq).mpr hzero
    | succ d =>
      apply (positive_grid_delay_iff hn (Nat.succ_pos d) hm E hE hb hq).mpr
      exact h ⟨_,(raw_delay_identity hm (Nat.succ_pos d)).1⟩ _

/-- The nonzero-return phases all begin one frame back. Phase zero also
includes the undelayed sample. -/
def admissibleFrameLags {m : ℕ} (j : Fin m) : Set ℕ := {ν | 0 < ν ∨ j.val = 0}

/-- Exact frequency and resonance characterization of the positive gains
of the literal physical realization (every fast-grid delay, including zero). -/
theorem physical_exact_gain_iff {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ : ℝ} (hb : 0<β) (hq : 0<β*γ) :
    let q := β*γ
    let D := (Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)
    let B := fun j : Fin m => Polynomial.C (q:ℂ) * X *
      (Joint.Phase.zNumerator n ((j.val:ℝ)/m)).map (algebraMap ℝ ℂ)
    (∀ d, SchurStable (gridMatrix E m β γ d).charpoly) ↔
      SchurStable D ∧ ∀ j : Fin m,
      (∀ z : ℂ, ‖z‖=1 → ‖(B j).eval z‖≤‖D.eval z‖) ∧
        ∀ ν ∈ admissibleFrameLags j, ∀ z : ℂ, ‖z‖=1 → z^ν * D.eval z ≠ (B j).eval z := by
  dsimp only
  rw [all_grid_delays_iff hn hm E hE hb hq]
  have hev (j : Fin m) : ∀ᶠ ν in Filter.atTop, ν ∈ admissibleFrameLags j :=
    (Filter.eventually_gt_atTop 0).mono (fun _ h => Or.inl h)
  let zeroPhase : Fin m := ⟨0,hm⟩
  have hzPhase : ((zeroPhase.val:ℝ)/m) = 0 := by simp [zeroPhase]
  constructor
  · rintro ⟨hz,h⟩
    have test (j : Fin m) := (Joint.GainBoundary.chain_phase_all_delay_iff n hq
      ((j.val:ℝ)/m) (admissibleFrameLags j) (hev j)).mp (by
        intro ν hv
        cases ν with
        | zero =>
          obtain h0 | h0 := hv
          · omega
          · simpa [h0] using hz
        | succ ν => exact h j ν)
    exact ⟨(test zeroPhase).1,fun j => (test j).2⟩
  · rintro ⟨hD,h⟩
    have test (j : Fin m) := (Joint.GainBoundary.chain_phase_all_delay_iff n hq
      ((j.val:ℝ)/m) (admissibleFrameLags j) (hev j)).mpr ⟨hD,h j⟩
    exact ⟨by simpa only [hzPhase] using test zeroPhase 0 (Or.inr rfl),
      fun j ν => test j (ν+1) (Or.inl (Nat.succ_pos ν))⟩

/-- Any admissible lag and fractional hold phase is realized by an actual
nonnegative continuous delay, including the zero-delay case. -/
theorem delay_for_phase {H θ : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (ht : θ < 1)
    (ν : ℕ) (h0 : ν=0 → θ=0) :
    ∃ τ : ℝ, 0 ≤ τ ∧ Transport.frameLag H τ = ν ∧ Transport.phase H τ = θ := by
  cases ν with
  | zero =>
    have hz := h0 rfl
    exact ⟨0,le_rfl,by simp [Transport.frameLag],by simp [Transport.phase,Transport.frameLag,hz]⟩
  | succ k =>
    let t := (k:ℝ)+1-θ
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hc : ⌈t⌉₊ = k+1 := by
      apply le_antisymm
      · apply Nat.ceil_le.mpr
        dsimp [t]
        push_cast
        linarith
      · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by dsimp [t]; linarith))
    have hr : H*t/H = t := by field_simp
    have hl : Transport.frameLag H (H*t) = k+1 := by simpa [Transport.frameLag,hr] using hc
    exact ⟨H*t,mul_nonneg hH.le ht0,hl,by rw [Transport.phase,hl,hr]; dsimp [t]; push_cast; ring⟩

/-- Continuous transport before sampling runs through all real held phases,
with lag zero possible only at phase zero. The physical retained matrix and
the polynomial family have exactly the same all-delay stability range. -/
theorem all_real_delays_iff {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ H : ℝ} (hb : 0<β) (hq : 0<β*γ) (hH : 0<H) :
    (∀ τ : ℝ, 0 ≤ τ → SchurStable
      (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly) ↔
      ∀ θ ∈ Set.Ico (0:ℝ) 1, ∀ ν : ℕ, (ν = 0 → θ = 0) →
      SchurStable (chainClosed n ν θ (β*γ)) := by
  constructor
  · intro h θ hθ ν h0
    obtain ⟨τ,hτ,hl,ht⟩ := delay_for_phase hH hθ.1 hθ.2 ν h0
    have hs := (retained_delay_iff hn hm E hE hb hq (Transport.zero_lag_phase hH hτ)).mp (h τ hτ)
    rwa [hl,ht] at hs
  · intro h τ hτ
    have h0 := Transport.zero_lag_phase hH hτ
    exact (retained_delay_iff hn hm E hE hb hq h0).mpr
      (h _ (Transport.phase_mem hH hτ) _ h0)

/-- Frequency and phase-resonance test for all real transport delays, with
no upper bound and without rounding a real delay to an integer grid point. -/
theorem physical_real_exact_gain_iff {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (E : Matrix (Fin n) (Fin n) ℂ) (hE : SchurStable E.charpoly)
    {β γ H : ℝ} (hb : 0<β) (hq : 0<β*γ) (hH : 0<H) :
    let q := β*γ
    let D := (Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)
    let B := fun θ : ℝ => Polynomial.C (q:ℂ) * X * (Joint.Phase.zNumerator n θ).map (algebraMap ℝ ℂ)
    (∀ τ : ℝ, 0 ≤ τ → SchurStable
      (matrix (Transport.frameLag H τ) E m β γ (Transport.phase H τ)).charpoly) ↔
      SchurStable D ∧ ∀ θ ∈ Set.Ico (0:ℝ) 1,
      (∀ z : ℂ, ‖z‖=1 → ‖(B θ).eval z‖≤‖D.eval z‖) ∧
        ∀ ν : ℕ, (ν=0 → θ=0) → ∀ z : ℂ, ‖z‖=1 → z^ν * D.eval z ≠ (B θ).eval z := by
  dsimp only
  rw [all_real_delays_iff hn hm E hE hb hq hH]
  let S := fun θ : ℝ => {ν : ℕ | ν=0 → θ=0}
  have hev (θ : ℝ) : ∀ᶠ ν in Filter.atTop, ν ∈ S θ :=
    (Filter.eventually_gt_atTop 0).mono (fun _ hv h => ((Nat.ne_of_gt hv) h).elim)
  constructor
  · intro h
    have hs (θ : ℝ) (ht : θ ∈ Set.Ico (0:ℝ) 1) :=
      (Joint.GainBoundary.chain_phase_all_delay_iff n hq θ (S θ) (hev θ)).mp (h θ ht)
    exact ⟨(hs 0 ⟨le_rfl,zero_lt_one⟩).1,fun θ ht => (hs θ ht).2⟩
  · rintro ⟨hD,h⟩ θ ht
    exact (Joint.GainBoundary.chain_phase_all_delay_iff n hq θ (S θ) (hev θ)).mpr ⟨hD,h θ ht⟩

end Joint.Frame
end
end CombinedSource94

/-! Source module Joint.GainGeometry -/
section CombinedSource95

/-! Sharp frequency geometry of a single held integrator and its endpoint. -/
noncomputable section
namespace Joint.GainGeometry
open Joint.Phase Polynomial

/-- Each phase is a barycentric combination of the two ends of the hold. -/
theorem one_phase (θ : ℝ) (s : ℂ) :
    atPhase 1 θ s = (θ:ℂ) + (1-θ)*s := by
  simp [atPhase, numerator]
  ring

private theorem unit_re_im {s : ℂ} (hs : ‖s‖=1) :
    s.re*s.re + s.im*s.im=1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, hs]; norm_num

/-- The gap against the most demanding phase, expressed in the real coordinate
`x=1-re(s)` on the unit circle. -/
theorem one_gap {s : ℂ} (hs : ‖s‖=1) (q : ℝ) :
    ‖den 1 q s‖^2 - q^2 =
      (4+8*q)*(1-s.re)^2 - 8*q*(1-s.re) + 3*q^2 := by
  have h := unit_re_im hs
  have hn : Complex.normSq (1-s) = 2*(1-s.re) := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hr : ((1-s)^2).re = 2*(1-s.re)^2-2*(1-s.re) := by
    simp [pow_two, Complex.mul_re]
    nlinarith
  change ‖(1-s)^2 + (2*(q:ℂ))‖^2 - q^2 = _
  rw [Complex.sq_norm, Complex.normSq_add, map_pow, hn]
  have hco : 2*(q:ℂ) = ((2*q:ℝ):ℂ) := by push_cast; rfl
  rw [hco, Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hr]
  ring

/-- Completing this quadratic locates the contact frequency and the precise threshold. -/
theorem one_gap_completed {s : ℂ} (hs : ‖s‖=1) (q : ℝ) :
    (1+2*q)*(‖den 1 q s‖^2 - q^2) =
      4*((1+2*q)*(1-s.re)-q)^2 + q^2*(6*q-1) := by
  rw [one_gap hs]
  ring

/-- If the gain exceeds the threshold the boundary inequality is strict for every phase. -/
theorem one_strict {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : 1/6 < q)
    {s : ℂ} (hs : ‖s‖=1) :
    ‖(q:ℂ)*atPhase 1 θ s‖ < ‖den 1 q s‖ := by
  have hpos : 0 < q := by linarith
  have hprod : 0 < (1+2*q)*(‖den 1 q s‖^2 - q^2) := by
    rw [one_gap_completed hs]
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_pos hpos) (by linarith))
  have gap := pos_of_mul_pos_right hprod (by linarith : 0 ≤ 1+2*q)
  have hr : q < ‖den 1 q s‖ := by nlinarith [norm_nonneg (den 1 q s)]
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  exact (mul_le_of_le_one_right hpos.le (atPhase_norm_le 1 hθ hθ' hs.le)).trans_lt hr

/-- When the gain equals one sixth, every phase obeys the weak gain test. -/
theorem one_endpoint_weak {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {s : ℂ} (hs : ‖s‖=1) :
    ‖((1/6:ℝ):ℂ)*atPhase 1 θ s‖ ≤ ‖den 1 (1/6) s‖ := by
  have h := one_gap_completed hs (1/6)
  have sq := sq_nonneg ((1+2*(1/6:ℝ))*(1-s.re)-1/6)
  have hr : 1/6 ≤ ‖den 1 (1/6) s‖ := by nlinarith [norm_nonneg (den 1 (1/6) s)]
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/6)]
  exact (mul_le_of_le_one_right (by norm_num) (atPhase_norm_le 1 hθ hθ' hs.le)).trans hr

private theorem exists_unit_re {u : ℝ} (hm : -1 ≤ u) (hp : u ≤ 1) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ s.re=u := by
  refine ⟨⟨u,Real.sqrt (1-u^2)⟩, ?_, rfl⟩
  have hv := Real.sq_sqrt (show 0 ≤ 1-u^2 by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+u) (by linarith : 0 ≤ 1-u)])
  have he : ‖(⟨u,Real.sqrt (1-u^2)⟩:ℂ)‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; dsimp; nlinarith
  nlinarith [norm_nonneg (⟨u,Real.sqrt (1-u^2)⟩:ℂ)]

/-- Below the threshold there is always a strict excess already at phase zero. -/
theorem one_subcritical_witness {q : ℝ} (hq : 0 < q) (hsmall : q<1/6) :
    ∃ s : ℂ, ‖s‖=1 ∧ ‖den 1 q s‖ < ‖(q:ℂ)*atPhase 1 0 s‖ := by
  have hd : 0 < 1+2*q := by linarith
  have hr : 0 ≤ q/(1+2*q) := by positivity
  have hr' : q/(1+2*q) ≤ 1 := (div_le_one hd).mpr (by linarith)
  obtain ⟨s,hs,hre⟩ := exists_unit_re (show -(1:ℝ) ≤ 1-q/(1+2*q) by linarith) (by linarith)
  refine ⟨s,hs,?_⟩
  have hf : (1+2*q)*(1-s.re)-q=0 := by rw [hre]; field_simp <;> ring
  have hh := one_gap_completed hs q
  rw [hf] at hh
  have hg : q^2*(6*q-1)<0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hq) (by linarith)
  have hg' : (1+2*q)*(‖den 1 q s‖^2-q^2)<0 := by linarith
  have hg'' := neg_of_mul_neg_right hg' hd.le
  simp only [one_phase, Complex.ofReal_zero, sub_zero, one_mul, zero_add, norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,hs,mul_one]
  nlinarith [norm_nonneg (den 1 q s)]

/-- The contact frequency has rational, nonintegral doubled real part. It cannot
be a root of unity since that trace would have to be an algebraic integer. -/
theorem contact_not_periodic {s : ℂ} (hr : s.re=7/8) {k : ℕ} (hk : 0 < k) : s^k ≠ 1 := by
  intro he
  have ha : IsIntegral ℤ s := IsIntegral.of_pow hk (he ▸ isIntegral_one)
  have he' : (starRingEnd ℂ s)^k=1 := by simpa using congrArg (starRingEnd ℂ) he
  have hb : IsIntegral ℤ (starRingEnd ℂ s) := IsIntegral.of_pow hk (he' ▸ isIntegral_one)
  have hc := ha.add hb
  rw [Complex.add_conj,hr] at hc
  have castEq : ((2 * (7/8) : ℝ):ℂ) = algebraMap ℚ ℂ (7/4:ℚ) := by norm_num
  rw [castEq] at hc
  have hh : IsIntegral ℤ (7/4:ℚ) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hc
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  change (z : ℚ) = 7/4 at hz
  have hden := congrArg Rat.den hz
  norm_num at hden

theorem one_phase_norm_sq (θ : ℝ) {s : ℂ} (hs : ‖s‖=1) :
    ‖atPhase 1 θ s‖^2 = 1-2*θ*(1-θ)*(1-s.re) := by
  rw [one_phase, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  linear_combination (1-θ)^2 * (unit_re_im hs)

private theorem contact_powers_injective {s : ℂ} (hs : ‖s‖=1) (hr : s.re=7/8) :
    Function.Injective (fun k : ℕ => s^k) := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have aux {a b : ℕ} (h : a ≤ b) (he : s^a=s^b) : a=b := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    by_contra hn
    have hk : 0 < k := by omega
    apply contact_not_periodic hr hk
    rw [pow_add] at he
    exact (mul_left_cancel₀ (pow_ne_zero a hs0)) (by simpa using he.symm)
  intro a b he
  cases le_total a b with
  | inl h => exact aux h he
  | inr h => exact (aux h he.symm).symm

/-- At the equality gain, exact resonance is impossible at every integer return lag.
Nonzero phases have strict numerator loss at the contact frequency. -/
theorem one_endpoint_nonresonance {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    {s : ℂ} (hs : ‖s‖=1) (ν : ℕ) :
    den 1 (1/6) s ≠ s^ν * (((1/6:ℝ):ℂ)*atPhase 1 θ s) := by
  intro he
  have heN := congrArg norm he
  simp only [norm_mul, norm_pow, hs, one_pow, one_mul, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/6)] at heN
  have hphase := atPhase_norm_le 1 hθ hθ'.le hs.le
  have hdle : ‖den 1 (1/6) s‖ ≤ 1/6 := by linarith
  have hc := one_gap_completed hs (1/6)
  have hd2 : ‖den 1 (1/6) s‖^2 ≤ (1/6:ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdle 2
  have hZ : (1+2*(1/6:ℝ))*(1-s.re)-1/6=0 := by
    nlinarith [sq_nonneg ((1+2*(1/6:ℝ))*(1-s.re)-1/6)]
  have hre : s.re=7/8 := by linarith
  have hd : ‖den 1 (1/6) s‖ = 1/6 := by rw [hZ] at hc; nlinarith [norm_nonneg (den 1 (1/6) s)]
  have ha : ‖atPhase 1 θ s‖=1 := by linarith
  have hn := one_phase_norm_sq θ hs
  rw [ha,hre] at hn
  have ht : θ=0 := by
    by_contra hne
    have hp := mul_pos (lt_of_le_of_ne hθ (Ne.symm hne)) (show 0<1-θ by linarith)
    nlinarith
  subst θ
  have hsum : s+starRingEnd ℂ s=(7/4:ℂ) := by rw [Complex.add_conj,hre]; norm_num
  have hprod : s*starRingEnd ℂ s=1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hs]; norm_num
  have hpoly : s^2-(7/4)*s+1=0 := by linear_combination s*hsum - hprod
  have htarg : s^(ν+1)=(4-3*s)/2 := by
    simp only [one_phase, Complex.ofReal_zero, sub_zero, one_mul, zero_add] at he
    change (1-s)^2+2*((1/6:ℝ):ℂ) = s^ν*(((1/6:ℝ):ℂ)*s) at he
    push_cast at he
    rw [pow_succ]
    linear_combination -6*he + 6*hpoly
  have htwo : ((4-3*s)/2)^2 = -s^3 := by
    linear_combination (s+4)*hpoly
  have hpow : s^((ν+1)*4)=s^6 := by
    rw [pow_mul,htarg,show (4:ℕ)=2*2 by norm_num,pow_mul,htwo]
    ring
  have hN := contact_powers_injective hs hre hpow
  omega


private abbrev forwardD (n : ℕ) (q : ℝ) :=
  (zDen n q).map (algebraMap ℝ ℂ)

private abbrev forwardB (n : ℕ) (q θ : ℝ) : ℂ[X] :=
  C (q:ℂ)*X*(zNumerator n θ).map (algebraMap ℝ ℂ)

private theorem forwardD_value (n : ℕ) (q : ℝ) {z : ℂ} (hz : z≠0) :
    (forwardD n q).eval z = z^(n+1)*den n q z⁻¹ := by
  rw [forwardD,eval_map,eval_zDen n q hz]

private theorem forwardB_value (n : ℕ) (q θ : ℝ) {z : ℂ} (hz : z≠0) :
    (forwardB n q θ).eval z = z^(n+1)*((q:ℂ)*atPhase n θ z⁻¹) := by
  simp only [forwardB, eval_mul, eval_C, eval_X,eval_map,eval_zNumerator _ _ hz]; ring

/-- Weak boundary comparison written in the reciprocal variable, for any order. -/
theorem reciprocal_comparison (n : ℕ) (q θ : ℝ) :
    (∀ z : ℂ, ‖z‖=1 → ‖(forwardB n q θ).eval z‖ ≤ ‖(forwardD n q).eval z‖) ↔
      ∀ s : ℂ, ‖s‖=1 → ‖(q:ℂ)*atPhase n θ s‖ ≤ ‖den n q s‖ := by
  have E {z : ℂ} (hz : ‖z‖=1) :
      ‖(forwardB n q θ).eval z‖ ≤ ‖(forwardD n q).eval z‖ ↔
        ‖(q:ℂ)*atPhase n θ z⁻¹‖ ≤ ‖den n q z⁻¹‖ := by
    have hz0 : z≠0 := by intro e; simp [e] at hz
    rw [forwardB_value n q θ hz0,forwardD_value n q hz0,norm_mul,norm_mul (z^(n+1)),norm_pow,hz,one_pow,one_mul,one_mul]
  constructor
  · intro h s hs
    have hs' : ‖s⁻¹‖=1 := by simp [hs]
    simpa using (E hs').mp (h s⁻¹ hs')
  · intro h z hz
    exact (E hz).mpr (h z⁻¹ (by simp [hz]))

/-- Conversion of exact unit-circle resonance to the lag equation in the reciprocal variable. -/
theorem reciprocal_nonresonance (n ν : ℕ) (q θ : ℝ) :
    (∀ z : ℂ, ‖z‖=1 → z^ν*(forwardD n q).eval z ≠ (forwardB n q θ).eval z) ↔
      ∀ s : ℂ, ‖s‖=1 → den n q s ≠ s^ν * ((q:ℂ)*atPhase n θ s) := by
  have E {z : ℂ} (hz : ‖z‖=1) :
      z^ν*(forwardD n q).eval z = (forwardB n q θ).eval z ↔
        den n q z⁻¹ = (z⁻¹)^ν * ((q:ℂ)*atPhase n θ z⁻¹) := by
    have hz0 : z≠0 := by intro e; simp [e] at hz
    rw [forwardD_value n q hz0,forwardB_value n q θ hz0,← mul_assoc, mul_comm (z^ν),mul_assoc]
    rw [mul_right_inj' (pow_ne_zero _ hz0),inv_pow,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hz0)]
  constructor
  · intro h s hs
    have hs' : ‖s⁻¹‖=1 := by simp [hs]
    simpa using mt (E hs').mpr (h s⁻¹ hs')
  · intro h z hz
    exact mt (E hz).mp (h z⁻¹ (by simp [hz]))

private theorem one_open_schur {q : ℝ} (hq : 0<q) :
    Article15.SchurStable (forwardD 1 q) := by
  have hD : forwardD 1 q = Joint.BackwardEuler.characteristic 2 (2*q) := by
    simp [forwardD, zDen, Joint.BackwardEuler.characteristic]
  rw [hD]
  apply (Joint.BackwardEuler.schur_iff_gain (n:=2) (by omega) (by positivity)).mpr
  rw [Nat.cast_ofNat, Real.cos_pi_div_two]; simpa


open Filter

/-- All phases at all lags are stable at or above the explicit threshold. -/
theorem one_phase_all_lags {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (hq : 1/6 ≤ q) :
    ∀ ν : ℕ, Article15.SchurStable (Joint.Chain.chainClosed 1 ν θ q) := by
  have hp : 0<q := by linarith
  have ha := Joint.GainBoundary.chain_phase_all_delay_iff 1 hp θ Set.univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
  apply fun ν => ha.mpr ?_ ν (Set.mem_univ _)
  refine ⟨one_open_schur hp,(reciprocal_comparison 1 q θ).mpr ?_,?_⟩
  · intro s hs
    rcases lt_or_eq_of_le hq with h|rfl
    · exact (one_strict hθ hθ'.le h hs).le
    · exact one_endpoint_weak hθ hθ'.le hs
  · intro k _
    apply (reciprocal_nonresonance 1 k q θ).mpr
    intro s hs
    rcases lt_or_eq_of_le hq with h|rfl
    · intro he
      have hn := congrArg norm he
      simp only [norm_mul (s^k),norm_pow,hs,one_pow,one_mul] at hn
      exact (one_strict hθ hθ'.le h hs).ne hn.symm
    · exact one_endpoint_nonresonance hθ hθ' hs k

/-- An eventually unrestricted collection of zero-phase delays already forces the exact gain. -/
theorem one_necessary {q : ℝ} (hq : 0<q) (S : Set ℕ) (hS : ∀ᶠ ν in atTop, ν ∈ S)
    (hs : ∀ ν ∈ S, Article15.SchurStable (Joint.Chain.chainClosed 1 ν 0 q)) : 1/6 ≤ q := by
  by_contra! h
  obtain ⟨s,hs1,hbad⟩ := one_subcritical_witness hq h
  have test := (Joint.GainBoundary.chain_phase_all_delay_iff 1 hq 0 S hS).mp hs
  exact not_le_of_gt hbad ((reciprocal_comparison 1 q 0).mp test.2.1 s hs1)

/-- Exact gain range for arbitrary measurement phase sets in [0,1) containing zero.
The permitted lags at each phase can include or omit lag zero. -/
theorem one_exact_gain {q : ℝ} (hq : 0<q) (phases : Set ℝ)
    (hzero : 0 ∈ phases) (hphase : phases ⊆ Set.Ico 0 1) (lags : ℝ → Set ℕ)
    (hfrequent : ∀ᶠ ν in atTop, ν ∈ lags 0) :
    (∀ θ ∈ phases, ∀ ν ∈ lags θ, Article15.SchurStable (Joint.Chain.chainClosed 1 ν θ q)) ↔
      1/6 ≤ q := by
  constructor
  · intro h
    exact one_necessary hq (lags 0) hfrequent (h 0 hzero)
  · intro h θ hθ ν _
    exact one_phase_all_lags (hphase hθ).1 (hphase hθ).2 h ν


/-- The order-one result on the actual physical fast-grid loop, including the
locally corrected model and all delay cells. -/
theorem one_physical_grid_iff {m : ℕ} (hm : 0 < m)
    (E : Matrix (Fin 1) (Fin 1) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ : ℝ} (hb : 0<β) (hq : 0<β*γ) :
    (∀ d, Article15.SchurStable (Joint.Frame.gridMatrix E m β γ d).charpoly) ↔
      1/6 ≤ β*γ := by
  rw [Joint.Frame.all_grid_delays_iff (by decide) hm E hE hb hq]
  constructor
  · intro h
    apply one_necessary hq Set.univ (Eventually.of_forall fun _ => Set.mem_univ _)
    intro ν _
    cases ν with
    | zero => exact h.1
    | succ k => simpa using h.2 ⟨0,hm⟩ k
  · intro h
    refine ⟨one_phase_all_lags (by norm_num) (by norm_num) h 0, ?_⟩
    intro j k
    exact one_phase_all_lags (by positivity)
      ((div_lt_one (by exact_mod_cast hm)).mpr (by exact_mod_cast j.isLt)) h (k+1)

/-- Exact order-one threshold for a continuous transport delay immediately before sampling. -/
theorem one_physical_real_iff {m : ℕ} (hm : 0<m)
    (E : Matrix (Fin 1) (Fin 1) ℂ) (hE : Article15.SchurStable E.charpoly)
    {β γ H : ℝ} (hb : 0<β) (hq : 0<β*γ) (hH : 0<H) :
    (∀ τ : ℝ, 0≤τ → Article15.SchurStable
      (Joint.Frame.matrix (Joint.Transport.frameLag H τ) E m β γ (Joint.Transport.phase H τ)).charpoly) ↔
      1/6 ≤ β*γ := by
  rw [Joint.Frame.all_real_delays_iff (by decide) hm E hE hb hq hH]
  constructor
  · intro h
    apply one_necessary hq Set.univ (Eventually.of_forall fun _ => Set.mem_univ _)
    exact fun ν _ => h 0 ⟨le_rfl,zero_lt_one⟩ ν (fun _ => rfl)
  · intro h θ hθ ν _
    exact one_phase_all_lags hθ.1 hθ.2 h ν

/-- Each phase-frequency pair gives a real quadratic in the physical gain. -/
theorem gain_quadratic (n : ℕ) (θ q : ℝ) (s : ℂ) :
    ‖den n q s‖^2 - ‖(q:ℂ)*atPhase n θ s‖^2 =
    (4-‖atPhase n θ s‖^2)*q^2 + 4*((1-s)^(n+1)).re*q + ‖(1-s)^(n+1)‖^2 := by
  let v : ℂ := (1-s)^(n+1)
  have he : den n q s = v + ((2*q:ℝ):ℂ) := by dsimp [v,den]; push_cast; ring
  rw [he,Complex.sq_norm,Complex.normSq_add,Complex.normSq_ofReal,Complex.conj_ofReal,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [← Complex.sq_norm v, norm_mul,mul_pow, Complex.sq_norm (q:ℂ),Complex.normSq_ofReal]
  dsimp only [v]; ring

/-- An open interval is excluded precisely when the completed square lies below
the positive discriminant. The vertices and half-widths are explicit in the
phase numerator and in the exposed denominator. -/
theorem strictly_excluded_gain_iff (n : ℕ) {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1) (q : ℝ)
    {s : ℂ} (hs : ‖s‖=1) :
    let a := 4-‖atPhase n θ s‖^2
    let r := ((1-s)^(n+1)).re
    let Δ := 4*r^2-a*‖(1-s)^(n+1)‖^2
    (‖den n q s‖ < ‖(q:ℂ)*atPhase n θ s‖) ↔
      0<Δ ∧ (-2*r-Real.sqrt Δ)/a < q ∧ q < (-2*r+Real.sqrt Δ)/a := by
  let a := 4-‖atPhase n θ s‖^2
  let r := ((1-s)^(n+1)).re
  let Δ := 4*r^2-a*‖(1-s)^(n+1)‖^2
  change _ ↔ 0<Δ ∧ (-2*r-Real.sqrt Δ)/a < q ∧ q < (-2*r+Real.sqrt Δ)/a
  have ha : 0<a := by
    have H := atPhase_norm_le n hθ hθ' hs.le
    have HH := pow_le_pow_left₀ (norm_nonneg _) H 2
    dsimp [a]; nlinarith
  have hquad : a*(‖den n q s‖^2-‖(q:ℂ)*atPhase n θ s‖^2) = (a*q+2*r)^2-Δ := by
    rw [gain_quadratic]; dsimp [a,r,Δ]; ring
  rw [div_lt_iff₀ ha, lt_div_iff₀ ha]
  constructor
  · intro hn
    have hp : ‖den n q s‖^2 < ‖(q:ℂ)*atPhase n θ s‖^2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    have hprod := mul_neg_of_pos_of_neg ha (sub_neg.mpr hp)
    rw [hquad] at hprod
    have hΔ : 0<Δ := by nlinarith [sq_nonneg (a*q+2*r)]
    have hh := Real.sq_sqrt hΔ.le
    refine ⟨hΔ,?_,?_⟩ <;> nlinarith [Real.sqrt_nonneg Δ,sq_nonneg (a*q+2*r-Real.sqrt Δ),sq_nonneg (a*q+2*r+Real.sqrt Δ)]
  · rintro ⟨hΔ,hlo,hhi⟩
    have hsq := Real.sq_sqrt hΔ.le
    have hlt : 0 < (Real.sqrt Δ - (a*q+2*r))*(Real.sqrt Δ+(a*q+2*r)) :=
      mul_pos (by linarith) (by linarith)
    have hneg : a*(‖den n q s‖^2-‖(q:ℂ)*atPhase n θ s‖^2)<0 := by rw [hquad]; nlinarith
    have hgap := neg_of_mul_neg_right hneg ha.le
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_neg.mp hgap)

end Joint.GainGeometry
end
end CombinedSource95

/-! Source module Joint.GainElimination -/
section CombinedSource96

/-! Critical gains of a weak polynomial frequency inequality. The frequency is
the outer variable and the gain is the coefficient-polynomial variable. -/
noncomputable section
namespace Joint.GainElimination
open Polynomial Set Filter
open scoped Topology

/-- Substitution of a real gain into all coefficients of a frequency polynomial. -/
def specialize (G : (ℝ[X])[X]) (q : ℝ) : ℝ[X] := G.map (evalRingHom q)

/-- A zero gap, nonnegative throughout the interval and positive at its ends,
must have zero frequency derivative. -/
theorem derivative_zero_of_contact (g : ℝ[X]) {l u x : ℝ} (hx : x ∈ Icc l u)
    (hweak : ∀ t ∈ Icc l u, 0 ≤ g.eval t) (hzero : g.eval x = 0)
    (hl : 0 < g.eval l) (hu : 0 < g.eval u) : g.derivative.eval x = 0 := by
  have hleft : l < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hright : x < u := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  have hmin : IsMinOn (fun t => g.eval t) (Icc l u) x :=
    fun t ht => hzero.trans_le (hweak t ht)
  simpa only [Polynomial.deriv] using (hmin.isLocalMin (Icc_mem_nhds hleft hright)).deriv_eq_zero

/-- Clearing the Bézout denominators over the rational-function field yields
a nonzero rational polynomial in the gain only. Both the identity and the
nonzeroness are preserved before any specialization. -/
theorem exists_rational_eliminant (F : Type*) [Field F] [CharZero F] [Algebra (ℚ[X]) F]
    [IsFractionRing (ℚ[X]) F] (G : (ℚ[X])[X])
    (hs : Squarefree (G.map (algebraMap (ℚ[X]) F))) :
    ∃ (R : ℚ[X]) (U V : (ℚ[X])[X]), R ≠ 0 ∧ U*G+V*G.derivative=C R := by
  let f := algebraMap (ℚ[X]) F
  have hc : IsCoprime (G.map f) (G.derivative.map f) := by
    rw [← derivative_map]
    exact PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨u,v,he⟩ := hc
  let S := nonZeroDivisors (ℚ[X])
  obtain ⟨a,ha⟩ := IsLocalization.integerNormalization_map_to_map S u
  obtain ⟨b,hb⟩ := IsLocalization.integerNormalization_map_to_map S v
  refine ⟨(a:ℚ[X])*(b:ℚ[X]), C (b:ℚ[X])*IsLocalization.integerNormalization S u,
    C (a:ℚ[X])*IsLocalization.integerNormalization S v,
    mul_ne_zero (nonZeroDivisors.coe_ne_zero a) (nonZeroDivisors.coe_ne_zero b), ?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective (ℚ[X]) F)
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,f,ha,hb,
    ← IsScalarTower.algebraMap_smul F (a:ℚ[X]) u, ← IsScalarTower.algebraMap_smul F (b:ℚ[X]) v,
    smul_eq_C_mul, map_mul]
  change u * (G.map f) + v * (G.derivative.map f) = 1 at he
  change _ = C (f (a:ℚ[X])) * C (f (b:ℚ[X]))
  linear_combination C (f (a:ℚ[X])) * C (f (b:ℚ[X])) * he

/-- A rational elimination identity transfers coefficient by coefficient to the
real parameter problem. -/
theorem rational_identity_map (G U V : (ℚ[X])[X]) (R : ℚ[X])
    (hb : U*G + V*G.derivative = C R) :
    let f := Polynomial.mapRingHom (algebraMap ℚ ℝ)
    U.map f * G.map f + V.map f * (G.map f).derivative = C (R.map (algebraMap ℚ ℝ)) := by
  simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,derivative_map] using
    congrArg (Polynomial.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))) hb

/-- A polynomial identity eliminates the frequency variable. It is enough to
supply any Bézout multiple of the resultant and check its coefficients. -/
theorem critical_gain_is_root (G U V : (ℝ[X])[X]) (R : ℝ[X])
    (hbez : U*G + V*G.derivative = C R) {l u q x : ℝ} (hx : x ∈ Icc l u)
    (hweak : ∀ t ∈ Icc l u, 0 ≤ (specialize G q).eval t)
    (hzero : (specialize G q).eval x = 0)
    (hl : 0 < (specialize G q).eval l) (hu : 0 < (specialize G q).eval u) :
    R.IsRoot q := by
  have hd := derivative_zero_of_contact _ hx hweak hzero hl hu
  have he := congrArg (fun p => (specialize p q).eval x) hbez
  simp only [specialize, derivative_map] at hd hzero
  simpa [specialize,hd,hzero] using he.symm

/-- For a nonzero eliminant there are only finitely many weakly admissible
gains at which the magnitude bound can be attained, when both endpoint
frequencies have positive gap. -/
theorem finite_critical_gains (G U V : (ℝ[X])[X]) (R : ℝ[X]) (hR : R ≠ 0)
    (hbez : U*G + V*G.derivative = C R) (l u : ℝ) :
    {q : ℝ | (∀ t ∈ Icc l u, 0 ≤ (specialize G q).eval t) ∧
      0 < (specialize G q).eval l ∧ 0 < (specialize G q).eval u ∧
      ∃ x ∈ Icc l u, (specialize G q).eval x = 0}.Finite := by
  apply (finite_setOf_isRoot hR).subset
  rintro q ⟨hw,hl,hu,x,hx,h0⟩
  exact critical_gain_is_root G U V R hbez hx hw h0 hl hu

/-- The gap minimum varies continuously with the gain on a fixed compact
frequency interval, including gains at which the minimizing frequency jumps. -/
def minimumGap (G : (ℝ[X])[X]) (l u q : ℝ) : ℝ :=
  sInf ((fun x => (specialize G q).eval x) '' Icc l u)

private theorem continuous_gap (G : (ℝ[X])[X]) :
    Continuous (fun t : ℝ × ℝ => (specialize G t.1).eval t.2) := by
  induction G using Polynomial.induction_on' with
  | add p r ihp ihr => simpa [specialize] using ihp.add ihr
  | monomial n c =>
    simpa [specialize] using (c.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem minimumGap_continuous (G : (ℝ[X])[X]) (l u : ℝ) :
    Continuous (minimumGap G l u) :=
  isCompact_Icc.continuous_sInf (continuous_gap G)

/-- A zero minimum gives a root of the eliminating polynomial. -/
theorem root_of_minimum_zero (G U V : (ℝ[X])[X]) (R : ℝ[X])
    (hbez : U*G + V*G.derivative = C R) {l u q : ℝ} (hlu : l ≤ u)
    (hl : 0 < (specialize G q).eval l) (hu : 0 < (specialize G q).eval u)
    (hzero : minimumGap G l u q = 0) : R.IsRoot q := by
  obtain ⟨x,hx,he,hmin⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
    (nonempty_Icc.mpr hlu) (specialize G q).continuous.continuousOn
  have hc : (specialize G q).eval x = 0 := he.symm.trans hzero
  exact critical_gain_is_root G U V R hbez hx (fun t ht => hc.symm.trans_le (hmin t ht)) hc hl hu

/-- A single test point suffices on any connected gain cell avoiding the
candidate roots, provided the endpoint frequencies have positive gap there. -/
theorem positive_minimum_on_cell (G U V : (ℝ[X])[X]) (R : ℝ[X])
    (hbez : U*G + V*G.derivative = C R) {l u : ℝ} (hlu : l ≤ u)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hs : ∀ q ∈ S, ¬ R.IsRoot q)
    (hl : ∀ q ∈ S, 0 < (specialize G q).eval l)
    (hu : ∀ q ∈ S, 0 < (specialize G q).eval u)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ S) (h₂ : q₂ ∈ S) :
    0 < minimumGap G l u q₁ ↔ 0 < minimumGap G l u q₂ := by
  have transfer {b c : ℝ} (hb : b ∈ S) (hc : c ∈ S)
      (hp : 0 < minimumGap G l u b) : 0 < minimumGap G l u c := by
    by_contra! h
    obtain ⟨q,hq,he⟩ := hS.intermediate_value hc hb
      (minimumGap_continuous G l u).continuousOn (show 0 ∈ Icc _ _ from ⟨h,hp.le⟩)
    exact hs q hq (root_of_minimum_zero G U V R hbez hlu (hl q hq) (hu q hq) he)
  exact ⟨transfer h₁ h₂,transfer h₂ h₁⟩

/-- The concrete cell test: away from the candidate roots, the weak
frequency inequality at one gain has the same truth value at every other
gain in the cell. -/
theorem weak_gain_on_cell (G U V : (ℝ[X])[X]) (R : ℝ[X])
    (hbez : U*G + V*G.derivative = C R) {l u : ℝ} (hlu : l ≤ u)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hs : ∀ q ∈ S, ¬ R.IsRoot q)
    (hl : ∀ q ∈ S, 0 < (specialize G q).eval l)
    (hu : ∀ q ∈ S, 0 < (specialize G q).eval u)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ S) (h₂ : q₂ ∈ S) :
    (∀ x ∈ Icc l u, 0 ≤ (specialize G q₁).eval x) ↔
      ∀ x ∈ Icc l u, 0 ≤ (specialize G q₂).eval x := by
  have cmp (q : ℝ) (hq : q ∈ S) :
      0 < minimumGap G l u q ↔ ∀ x ∈ Icc l u, 0 ≤ (specialize G q).eval x := by
    obtain ⟨x,hx,he,hmin⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
      (nonempty_Icc.mpr hlu) (specialize G q).continuous.continuousOn
    change minimumGap G l u q = _ at he
    constructor
    · intro hp t ht
      exact (he ▸ hp).le.trans (hmin t ht)
    · intro hw
      have hne : minimumGap G l u q ≠ 0 :=
        mt (root_of_minimum_zero G U V R hbez hlu (hl q hq) (hu q hq)) (hs q hq)
      exact lt_of_le_of_ne (le_trans (hw x hx) he.ge) (Ne.symm hne)
  exact (cmp q₁ h₁).symm.trans ((positive_minimum_on_cell G U V R
    hbez hlu S hS hs hl hu h₁ h₂).trans (cmp q₂ h₂))

/-- A squarefree rational frequency polynomial has a single nonzero rational
gain polynomial containing all weak contact gains with strict interval
endpoints. Thus every such contact gain is real algebraic. -/
theorem rational_contact_candidates (F : Type*) [Field F] [CharZero F] [Algebra (ℚ[X]) F]
    [IsFractionRing (ℚ[X]) F] (G : (ℚ[X])[X])
    (hs : Squarefree (G.map (algebraMap (ℚ[X]) F))) :
    let G' := G.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))
    ∃ R : ℚ[X], R ≠ 0 ∧ ∀ {l u q x : ℝ}, x ∈ Icc l u →
      (∀ t ∈ Icc l u, 0 ≤ (specialize G' q).eval t) →
      (specialize G' q).eval x = 0 →
      0 < (specialize G' q).eval l → 0 < (specialize G' q).eval u →
      aeval q R = 0 ∧ IsAlgebraic ℚ q := by
  obtain ⟨R,U,V,hn,hb⟩ := exists_rational_eliminant F G hs
  refine ⟨R,hn,?_⟩
  intro l u q x hx hw he hl hu
  have hh := critical_gain_is_root _ _ _ _ (rational_identity_map G U V R hb) hx hw he hl hu
  have hz : aeval q R=0 := by
    simpa only [IsRoot,eval_map,aeval_def] using hh
  exact ⟨hz, R, hn,hz⟩

/-- Frequency polynomial for the phase-zero single integrator in the
coordinate x = 1 - Re(s), x ∈ [0,2]. -/
def firstGap : (ℝ[X])[X] :=
  C (4+8*X) * X^2 - C (8*X) * X + C (3*X^2)

def firstEliminant : ℝ[X] := 16*X^2*(6*X-1)

theorem first_gap_value {s : ℂ} (hs : ‖s‖=1) (q : ℝ) :
    (specialize firstGap q).eval (1-s.re) = ‖Joint.Phase.den 1 q s‖^2-q^2 := by
  rw [Joint.GainGeometry.one_gap hs]
  simp [specialize,firstGap]

/-- An explicit Bézout identity for the phase that determines the sharp
first-order threshold. -/
theorem first_bezout :
    C (4*(4+8*X)) * firstGap +
      (-(C (2*(4+8*X))*X-C (8*X)))*firstGap.derivative = C firstEliminant := by
  simp only [firstGap,firstEliminant,derivative_add,derivative_mul,derivative_sub,
    derivative_C, derivative_X_pow, derivative_X, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
  ring

end Joint.GainElimination
end
end CombinedSource96

/-! Source module Joint.GainPrimitive -/
section CombinedSource97

/-! Transporting the squarefreeness of a bivariate gain polynomial from the
gain variable to the frequency variable by exchanging the two indeterminates. -/
noncomputable section
namespace Joint.GainPrimitive
open Polynomial IsLocalization
open scoped nonZeroDivisors

/-- A primitive squarefree polynomial remains squarefree over the fraction
field, by clearing denominators of each proposed repeated factor. -/
theorem squarefree_fraction_of_primitive {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p : R[X]} (hp : p.IsPrimitive) (hs : Squarefree p) :
    Squarefree (p.map (algebraMap R K)) := by
  intro d hd
  let f := algebraMap R K
  let t := integerNormalization R⁰ d
  have hd0 : d ≠ 0 := by
    intro he
    rw [he,zero_mul,zero_dvd_iff] at hd
    exact hp.ne_zero ((Polynomial.map_injective _ (IsFractionRing.injective R K))
      (by rw [hd]; simp))
  obtain ⟨⟨c,hc⟩,he⟩ := integerNormalization_map_to_map R⁰ d
  rw [Subtype.coe_mk,Algebra.smul_def,Polynomial.algebraMap_apply] at he
  have hc' : f c ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have hcU : IsUnit (C (f c) : K[X]) := IsUnit.map C (isUnit_iff_ne_zero.mpr hc')
  have ht : t.primPart.map f ∣ d := by
    apply hcU.dvd_mul_left.mp
    change t.primPart.map f ∣ C (algebraMap R K c)*d
    rw [← he]
    exact Polynomial.map_dvd f t.primPart_dvd
  have hdiv : t.primPart*t.primPart ∣ p := by
    apply (t.isPrimitive_primPart.mul t.isPrimitive_primPart).dvd_of_fraction_map_dvd_fraction_map hp (K:=K)
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul ht ht).trans hd
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0 (hs _ hdiv)

/-- The nonzero content becomes a unit over the fraction field, so the
polynomial itself need not be primitive in this direction. -/
theorem squarefree_fraction {R K : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] {p : R[X]} (hs : Squarefree p) :
    Squarefree (p.map (algebraMap R K)) := by
  have hh : Squarefree (p.primPart.map (algebraMap R K)) :=
    squarefree_fraction_of_primitive p.isPrimitive_primPart
      (Squarefree.squarefree_of_dvd p.primPart_dvd hs)
  have hc : p.content ≠ 0 := fun h => hs.ne_zero (content_eq_zero_iff.mp h)
  have hc' : (algebraMap R K) p.content ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc
  have hu : IsUnit (C ((algebraMap R K) p.content) : K[X]) :=
    IsUnit.map C (isUnit_iff_ne_zero.mpr hc')
  intro d hd
  rw [p.eq_C_content_mul_primPart,Polynomial.map_mul,map_C] at hd
  exact hh d (hu.dvd_mul_left.mp hd)

/-- Exchange the two indeterminates in the iterated polynomial ring. -/
def swap (k : Type*) [CommRing k] : k[X][X] →+* k[X][X] :=
  eval₂RingHom (mapRingHom C) (C X)

@[simp] theorem swap_C {k : Type*} [CommRing k] (p : k[X]) :
    swap k (C p) = p.map C := by simp [swap]

@[simp] theorem swap_X {k : Type*} [CommRing k] :
    swap k (X : k[X][X]) = C X := by simp [swap]

@[simp] theorem swap_map_C {k : Type*} [CommRing k] (p : k[X]) :
    swap k (p.map C) = C p := by
  have hh : (swap k).comp (mapRingHom (C : k →+* k[X])) = (C : k[X] →+* k[X][X]) := by
    apply Polynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun hh p

theorem swap_twice {k : Type*} [CommRing k] (p : k[X][X]) : swap k (swap k p)=p := by
  have hh : (swap k).comp (swap k) = RingHom.id _ := by
    apply Polynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun hh p

/-- The order of the two polynomial variables cannot change whether a square divides the polynomial. -/
theorem squarefree_swap {k : Type*} [CommRing k] {p : k[X][X]} (hs : Squarefree p) :
    Squarefree (swap k p) := by
  intro d hd
  have hd' := map_dvd (swap k) hd
  rw [map_mul,swap_twice] at hd'
  have hu := IsUnit.map (swap k) (hs _ hd')
  rwa [swap_twice] at hu

/-- After exchange of variables and passage to the rational function field in
the gain, the frequency polynomial and its derivative admit a Bézout identity. -/
theorem coprime_frequency_derivative {k K : Type*} [Field k]
    [Field K] [CharZero K] [Algebra k[X] K] [IsFractionRing k[X] K]
    {p : k[X][X]} (hs : Squarefree p) :
    let f := (swap k p).map (algebraMap k[X] K)
    IsCoprime f f.derivative := by
  classical
  exact PerfectField.separable_iff_squarefree.mpr
    (squarefree_fraction (squarefree_swap hs))

/-- Bivariate squarefreeness alone supplies a nonzero polynomial in the gain
whose multiples are polynomial combinations of the gap and its frequency derivative. -/
theorem exists_gain_bezout {p : ℚ[X][X]} (hs : Squarefree p) :
    ∃ (R₀ : ℚ[X]) (u v : ℚ[X][X]), R₀ ≠ 0 ∧
      u*(swap ℚ p)+v*(swap ℚ p).derivative=C R₀ := by
  apply Joint.GainElimination.exists_rational_eliminant (FractionRing ℚ[X])
  exact squarefree_fraction (squarefree_swap hs)

end Joint.GainPrimitive
end
end CombinedSource97

/-! Source module Joint.GainWitness -/
section CombinedSource98

/-! A concrete nonzero discriminant witness. At the unit-circle point
s=-exp(-π i/a), the nonzero number (1-s)^a is purely imaginary.
Consequently the quadratic gain gap has negative discriminant there
for every admissible phase. -/
noncomputable section
namespace Joint.GainWitness

/-- The order-independent choice of a unit circle frequency on which the
free integrator difference power is purely imaginary and nonzero. -/
theorem imaginary_power (a : ℕ) (ha : 2 ≤ a) :
    ∃ s : ℂ, ‖s‖=1 ∧ (1-s)^a ≠ 0 ∧ ((1-s)^a).re=0 := by
  let t : ℝ := Real.pi / (2*(a:ℝ))
  have hap : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have han : (a:ℂ) ≠ 0 := by exact_mod_cast hap.ne'
  have ht : 0 < t := div_pos Real.pi_pos (by positivity)
  have hlt : t < Real.pi/2 := by
    apply (div_lt_iff₀ (show 0<2*(a:ℝ) by positivity)).mpr
    have haa : (2:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_right haa Real.pi_pos.le,Real.pi_pos]
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hlt⟩
  let w : ℂ := Complex.exp (-(t:ℂ)*Complex.I)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hid : (1 - (-w^2)) = (((2*Real.cos t : ℝ):ℂ)*w) := by
    have he : Complex.exp ((t:ℂ)*Complex.I) = w⁻¹ := by
      rw [← Complex.exp_neg]
      simp [w]
    rw [Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,he]
    change 1 - -w^2 = (2:ℂ)*((w⁻¹+w)/2)*w
    field_simp [hw]
    ring
  have hwPow : w^a = -Complex.I := by
    rw [show w^a=Complex.exp (a*(-(t:ℂ)*Complex.I)) by rw [Complex.exp_nat_mul]]
    have he : (a:ℂ)*(-(t:ℂ)*Complex.I) = -Real.pi/2*Complex.I := by
      dsimp [t]
      push_cast
      field_simp [han] <;> ring
    rw [he,Complex.exp_neg_pi_div_two_mul_I]
  refine ⟨-w^2,?_,?_,?_⟩
  · have hn := Complex.norm_exp_ofReal_mul_I (-t)
    rw [norm_neg,norm_pow,show ‖w‖=1 by simpa [w] using hn,one_pow]
  · rw [hid,mul_pow,hwPow,← Complex.ofReal_pow]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by positivity))) (neg_ne_zero.mpr Complex.I_ne_zero)
  · rw [hid,mul_pow,hwPow,← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.I_re,
      neg_zero, mul_zero, Complex.neg_im,Complex.I_im,zero_mul,sub_zero]

/-- At this frequency the discriminant of c q² + 4 Re(v) q + |v|²
is strictly negative for every c ≥ 3. -/
theorem gap_discriminant_negative (a : ℕ) (ha : 2 ≤ a) :
    ∃ s : ℂ, ‖s‖=1 ∧ ∀ c : ℝ, 3 ≤ c →
      (4*((1-s)^a).re)^2 - 4*c*Complex.normSq ((1-s)^a) < 0 := by
  obtain ⟨s,hs,hv,hr⟩ := imaginary_power a ha
  refine ⟨s,hs,?_⟩
  intro c hc
  have hp := Complex.normSq_pos.mpr hv
  rw [hr]
  nlinarith [mul_pos (by linarith : 0 < c) hp]

/-- The actual bivariate physical gap, seen as a quadratic in the gain,
has a nonzero frequency-polynomial discriminant for every admissible phase. -/
theorem cosine_discriminant_ne_zero {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ θ)
    (ht : θ ≤ 1) :
    (4*GainCosine.cosineR (n+1))^2 -
      4*GainCosine.cosineC n θ*GainCosine.cosinePower (n+1) ≠ 0 := by
  obtain ⟨s,hs,hh⟩ := gap_discriminant_negative (n+1) (by omega)
  have hc : 3 ≤ (GainCosine.cosineC n θ).eval s.re := by
    rw [GainCosine.cosineC_eval hs,← Complex.sq_norm]
    have h := Phase.atPhase_norm_le n hθ ht hs.le
    nlinarith [sq_nonneg (1-‖Phase.atPhase n θ s‖),
      mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 1+‖Phase.atPhase n θ s‖)]
  have he := hh _ hc
  intro hzero
  have heval := congrArg (Polynomial.eval s.re) hzero
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    GainCosine.cosineR_eval hs,GainCosine.cosinePower_eval hs,Polynomial.eval_zero] at heval
  linarith

end Joint.GainWitness
end
end CombinedSource98

/-! Source module Joint.GainCandidates -/
section CombinedSource99

/-! No coefficient-certificate hypotheses about the unknown plant phase
are needed here. A rational phase of the actual integrator produces a nonzero
eliminating polynomial in q, with a real-frequency Bézout identity. -/
noncomputable section
namespace Joint.GainCandidates
open Polynomial Joint.GainRational Joint.GainPrimitiveAbstract
open Joint.GainPrimitive Joint.GainElimination

def inGain (n : ℕ) (θ : ℚ) : ℚ[X][X] :=
  gainQuad (cRat n θ) (4*rRat (n+1)) (bRat (n+1))

theorem swap_inGain (n : ℕ) (θ : ℚ) :
    swap ℚ (inGain n θ) = rationalGap n θ := by
  simp only [inGain, gainQuad, map_add, map_mul, map_pow, swap_C, swap_X,
    rationalGap, Polynomial.map_mul, Polynomial.map_ofNat, C_pow, C_mul, map_ofNat]
  ring

private theorem dcCoefficient (n : ℕ) (θ : ℚ) : (cRat n θ).eval 1 ≠ 0 := by
  have h := Joint.GainCosine.cosineC_eval (s:=1) (by simp) n (θ:ℝ)
  have he : Joint.Phase.atPhase n (θ:ℝ) 1 = 1 := by
    simp [Joint.Phase.atPhase, eval₂_at_apply, Joint.Phase.eval_one]
  rw [← cRat_real, he] at h
  have hh : ((cRat n θ).map (algebraMap ℚ ℝ)).eval ((algebraMap ℚ ℝ) 1) = 3 := by
    norm_num at h ⊢
    exact h
  rw [eval_map,eval₂_at_apply] at hh
  intro hz
  simp [hz] at hh

theorem inGain_squarefree {n : ℕ} (hn : 0 < n) {θ : ℚ} (hθ : 0 ≤ θ) (ht : θ ≤ 1) :
    Squarefree (inGain n θ) := by
  apply squarefree_of_primitive_quadratic
  · exact Joint.GainContent.primitive_in_gain (n+1) (dcCoefficient n θ) _
  · intro h
    have hc := congrArg (Polynomial.map (algebraMap ℚ ℝ)) h
    exact Joint.GainWitness.cosine_discriminant_ne_zero (θ:=(θ:ℝ)) hn (by exact_mod_cast hθ) (by exact_mod_cast ht)
      (by simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_zero,cRat_real,rRat_real,bRat_real] using hc)

/-- The specialized gap of the actual held chain admits a rational candidate polynomial
for every rational measurement phase and every positive chain order. -/
theorem physical_eliminant {n : ℕ} (hn : 0 < n) {θ : ℚ} (hθ : 0 ≤ θ) (ht : θ ≤ 1) :
    ∃ (R : ℚ[X]) (U V : ℝ[X][X]), R ≠ 0 ∧
      U * Joint.GainCosine.G n (θ:ℝ) + V * (Joint.GainCosine.G n (θ:ℝ)).derivative =
        C (R.map (algebraMap ℚ ℝ)) := by
  obtain ⟨R,U,V,hr,hb⟩ := exists_gain_bezout (inGain_squarefree hn hθ ht)
  rw [swap_inGain] at hb
  refine ⟨R,U.map (mapRingHom (algebraMap ℚ ℝ)),V.map (mapRingHom (algebraMap ℚ ℝ)),hr,?_⟩
  have h := rational_identity_map _ _ _ _ hb
  simpa only [rationalGap_real] using h

/-- The physical return has gain at most one at one measurement phase. -/
def weakAt (n : ℕ) (θ q : ℝ) : Prop :=
  ∀ s : ℂ, ‖s‖=1 → ‖(q:ℂ)*Joint.Phase.atPhase n θ s‖ ≤ ‖Joint.Phase.den n q s‖

/-- An actual rational phase admits a finite set of real algebraic gains.
Off this set, the entire weak gain condition has one truth value on each
connected positive gain cell. At every passing gain in such a cell the
inequality is strict at every frequency. -/
theorem fixed_phase_gain_cells {n : ℕ} (hn : 0<n) {θ : ℚ} (hθ : 0≤θ) (ht : θ≤1) :
    ∃ R : ℚ[X], R≠0 ∧
      (∀ (S : Set ℝ), IsPreconnected S → (∀ q∈S, 0<q) →
        (∀ q∈S, aeval q R ≠ 0) → ∀ q₁∈S, ∀ q₂∈S,
        (weakAt n θ q₁ ↔ weakAt n θ q₂)) ∧
      (∀ q : ℝ, 0<q → aeval q R≠0 → weakAt n θ q →
        ∀ s : ℂ, ‖s‖=1 → ‖(q:ℂ)*Joint.Phase.atPhase n θ s‖ < ‖Joint.Phase.den n q s‖) := by
  obtain ⟨R,U,V,hr,hb⟩ := physical_eliminant hn hθ ht
  have hθr : 0 ≤ (θ:ℝ) := by exact_mod_cast hθ
  have htr : (θ:ℝ) ≤ 1 := by exact_mod_cast ht
  let G := Joint.GainCosine.G n (θ:ℝ)
  have hl (q : ℝ) (hq : 0<q) : 0 < (specialize G q).eval (-1) :=
    Joint.GainCosine.G_at_neg_one_pos hθr htr hq
  have hu (q : ℝ) (hq : 0<q) : 0 < (specialize G q).eval 1 := by
    change 0 < ((Joint.GainCosine.G n (θ:ℝ)).map (evalRingHom q)).eval 1
    rw [Joint.GainCosine.G_at_one]
    positivity
  have hnR {q : ℝ} (h : aeval q R ≠ 0) : ¬ (R.map (algebraMap ℚ ℝ)).IsRoot q := by
    simpa only [IsRoot,eval_map,aeval_def] using h
  refine ⟨R,hr,?_,?_⟩
  · intro S hS hp hR q₁ h₁ q₂ h₂
    exact (Joint.GainCosine.weak_unit_iff n θ q₁).trans
      ((weak_gain_on_cell G U V _ hb (by norm_num : (-1:ℝ)≤1) S hS
        (fun q hq => hnR (hR q hq)) (fun q hq => hl q (hp q hq)) (fun q hq => hu q (hp q hq))
        h₁ h₂).trans (Joint.GainCosine.weak_unit_iff n θ q₂).symm)
  · intro q hq hR hw s hs
    apply lt_of_le_of_ne (hw s hs)
    intro he
    have hc : (specialize G q).eval s.re = 0 := by
      change ((Joint.GainCosine.G n (θ:ℝ)).map (evalRingHom q)).eval s.re=0
      rw [Joint.GainCosine.G_frequency hs,he,sub_self]
    have hx : s.re ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp ((Complex.abs_re_le_norm s).trans hs.le)
    exact hnR hR (critical_gain_is_root G U V _ hb hx ((Joint.GainCosine.weak_unit_iff n θ q).mp hw)
      hc (hl q hq) (hu q hq))

/-- Product of the phase eliminants. The same finite set of algebraic
candidate gains works for all phases of the fixed sampling grid. -/
theorem fixed_grid_gain_cells {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    ∃ R : ℚ[X], R≠0 ∧
      {q : ℝ | aeval q R=0}.Finite ∧ (∀ q : ℝ, aeval q R=0 → IsAlgebraic ℚ q) ∧
      (∀ (S : Set ℝ), IsPreconnected S → (∀ q∈S, 0<q) →
        (∀ q∈S, aeval q R ≠ 0) → ∀ q₁∈S, ∀ q₂∈S,
          ((∀ j : Fin m, weakAt n ((j.val:ℝ)/m) q₁) ↔
            ∀ j : Fin m, weakAt n ((j.val:ℝ)/m) q₂)) ∧
      (∀ q : ℝ, 0<q → aeval q R≠0 → ∀ j : Fin m, weakAt n ((j.val:ℝ)/m) q →
        ∀ s : ℂ, ‖s‖=1 →
          ‖(q:ℂ)*Joint.Phase.atPhase n ((j.val:ℝ)/m) s‖ < ‖Joint.Phase.den n q s‖) := by
  classical
  let θ (j : Fin m) : ℚ := (j.val:ℚ)/m
  have hp (j : Fin m) : 0 ≤ θ j := by dsimp [θ]; positivity
  have ht (j : Fin m) : θ j ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hm : 0 < (m:ℚ))).mpr
    exact_mod_cast j.isLt.le
  choose T hT hc hstrict using fun j : Fin m => fixed_phase_gain_cells hn (hp j) (ht j)
  let R : ℚ[X] := ∏ j, T j
  have hR : R≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hT j)
  have he {q : ℝ} (h : aeval q R≠0) (j : Fin m) : aeval q (T j) ≠ 0 := by
    intro hz
    apply h
    simpa [R] using
      (Finset.prod_eq_zero (s:=Finset.univ) (f:=fun i => aeval q (T i)) (Finset.mem_univ j) hz)
  have hphase (j : Fin m) : (θ j:ℝ) = (j.val:ℝ)/m := by simp [θ]
  have hmap : R.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hR
  refine ⟨R,hR,?_,(fun q hz => ⟨R,hR,hz⟩),?_,?_⟩
  · apply (Polynomial.finite_setOf_isRoot hmap).subset
    intro q hq
    simpa only [Set.mem_setOf_eq,IsRoot,eval_map,aeval_def] using hq
  · intro S hS hpos hnone q₁ h₁ q₂ h₂
    apply forall_congr'
    intro j
    rw [← hphase j]
    exact hc j S hS hpos (fun q hq => he (hnone q hq) j) q₁ h₁ q₂ h₂
  · intro q hpos hnone j
    rw [← hphase j]
    exact hstrict j q hpos (he hnone j)

end Joint.GainCandidates
end
end CombinedSource99

/-! Source module Joint.GainDenominator -/
section CombinedSource100

/-! Exact exposed-denominator condition in the physical all-delay gain test. -/
noncomputable section
namespace Joint.GainDenominator
open Polynomial

/-- After opening the delayed return, the chronological chain has the
backward-Euler denominator of order n+1 and proportional gain 2q. -/
theorem physical_denominator_schur_iff {n : ℕ} (hn : 0<n) {q : ℝ} (hq : 0<q) :
    Article15.SchurStable ((Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)) ↔
      (2*Real.cos (Real.pi / (n+1:ℕ)))^(n+1) < 2*q := by
  have he : (Joint.Phase.zDen n q).map (algebraMap ℝ ℂ) =
      Joint.BackwardEuler.characteristic (n+1) (2*q) := by
    simp [Joint.Phase.zDen,Joint.BackwardEuler.characteristic]
  rw [he]
  exact Joint.BackwardEuler.schur_iff_gain (by omega) (by positivity)

end Joint.GainDenominator
end
end CombinedSource100

/-! Source module Joint.HighGain -/
section CombinedSource101

/-! Large-gain limits for the synchronized chain. Every root of the limiting
polynomial is approached by actual finite-gain poles. -/

noncomputable section
namespace Joint.Chain

open Polynomial Filter Real
open scoped Topology

/-- After division by the gain the constant-in-gain term of the characteristic polynomial
vanishes; the zero-phase numerator is the normalized Eulerian sampling numerator. -/
def highGainPolynomial (n d : ℕ) (θ : ℝ) : ℂ[X] :=
  X * (2 * X^(n+d) - (Phase.zNumerator n θ).map (algebraMap ℝ ℂ))

theorem highGain_identity (n d : ℕ) (θ q : ℝ) :
    chainClosed n d θ q = X^d * (X-1)^(n+1) + C (q : ℂ) * highGainPolynomial n d θ := by
  have hm : (C (2*q) : ℝ[X]).map (algebraMap ℝ ℂ) = 2 * C (q : ℂ) := by
    rw [Polynomial.map_C]
    change C ((2*q : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, C_mul]
    norm_num
    exact Or.inl (map_ofNat C 2)
  simp only [chainClosed, highGainPolynomial, Phase.zDen, Polynomial.map_add,
    Polynomial.map_mul, hm, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, pow_add, pow_one]
  ring


private theorem invGain : Tendsto (fun q : ℝ => (q : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [← Complex.ofReal_inv, ← Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero

theorem highGain_normalized {q : ℝ} (hq : q ≠ 0) (n d : ℕ) (θ : ℝ) :
    C ((q : ℂ)⁻¹) * chainClosed n d θ q =
    C ((q : ℂ)⁻¹) * (X^d * (X-1)^(n+1)) + highGainPolynomial n d θ := by
  have hc : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [highGain_identity, mul_add, ← mul_assoc (C ((q:ℂ)⁻¹)) (C (q:ℂ)), ← C_mul,
    inv_mul_cancel₀ hc, C_1, one_mul]

/-- At each coefficient, `q⁻¹ Φ` tends to the polynomial displayed in Appendix C. -/
theorem highGain_coeff (n d k : ℕ) (θ : ℝ) :
    Tendsto (fun q : ℝ => (C ((q : ℂ)⁻¹) * chainClosed n d θ q).coeff k)
      atTop (𝓝 ((highGainPolynomial n d θ).coeff k)) := by
  have H := (invGain.mul_const ((X^d * (X-1)^(n+1) : ℂ[X]).coeff k)).add_const
    ((highGainPolynomial n d θ).coeff k)
  simp only [zero_mul, zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [highGain_normalized hq.ne', coeff_add, coeff_C_mul]

theorem highGain_eval (n d : ℕ) (θ : ℝ) (z : ℂ) :
    Tendsto (fun q : ℝ => (C ((q : ℂ)⁻¹) * chainClosed n d θ q).eval z)
      atTop (𝓝 ((highGainPolynomial n d θ).eval z)) := by
  have H := (invGain.mul_const ((X^d * (X-1)^(n+1) : ℂ[X]).eval z)).add_const
    ((highGainPolynomial n d θ).eval z)
  simp only [zero_mul, zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  simp only [highGain_normalized hq.ne', eval_add, eval_mul, eval_C]

/-- A root-free disc controls the ratio of two polynomial values by the product over roots. -/
private theorem polynomial_distance_ratio {p : ℂ[X]} {a b : ℂ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ r ∈ p.roots, ε ≤ ‖a-r‖) :
    ‖p.eval b‖ ≤ (1 + ‖b-a‖/ε)^p.natDegree * ‖p.eval a‖ := by
  let c := 1 + ‖b-a‖/ε
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have compare (m : Multiset ℂ) (hm : ∀ r ∈ m, ε ≤ ‖a-r‖) :
      ‖(m.map (fun r => b-r)).prod‖ ≤ c^m.card * ‖(m.map (fun r => a-r)).prod‖ := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r rs ih =>
      have hr := hm r (by simp)
      have hd : ‖b-r‖ ≤ c*‖a-r‖ := by
        have h1 := mul_le_mul_of_nonneg_left hr (div_nonneg (norm_nonneg (b-a)) he.le)
        rw [div_mul_cancel₀ _ he.ne'] at h1
        exact (norm_sub_le_norm_sub_add_norm_sub b a r).trans (by dsimp [c]; linarith)
      have hp := ih (fun s hs => hm s (Multiset.mem_cons_of_mem hs))
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
      exact (mul_le_mul hd hp (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).trans_eq (by ring)
  rw [eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p) b,
    eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p) a, norm_mul, norm_mul,
    natDegree_eq_card_roots (IsAlgClosed.splits p), Polynomial.map_id]
  exact (mul_le_mul_of_nonneg_left (compare p.roots h) (norm_nonneg _)).trans_eq (by dsimp [c]; ring)

private theorem highGain_degree_le (n d : ℕ) (θ : ℝ) :
    (highGainPolynomial n d θ).natDegree ≤ n+d+1 := by
  apply (natDegree_mul_le ..).trans
  apply (Nat.add_le_add (by simp : (X : ℂ[X]).natDegree ≤ 1) (natDegree_sub_le ..)).trans
  rw [Nat.add_comm 1]
  apply Nat.add_le_add_right
  apply max_le
  · exact (natDegree_mul_le ..).trans (by simp)
  · exact natDegree_map_le.trans ((zNum_degree n θ).trans (by omega))

private theorem normalized_degree_le (n d : ℕ) (θ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (C ((q : ℂ)⁻¹) * chainClosed n d θ q).natDegree ≤ n+d+1 := by
  rw [highGain_normalized hq]
  apply natDegree_add_le_of_degree_le _ (highGain_degree_le ..)
  apply (natDegree_C_mul_le ..).trans (natDegree_mul_le .. |>.trans ?_)
  rw [natDegree_X_pow, natDegree_pow, ← C_1, natDegree_X_sub_C]
  omega

private theorem highGain_at_one (n d : ℕ) (θ : ℝ) :
    (highGainPolynomial n d θ).eval 1 = 1 := by
  have h := Phase.eval_zNumerator n θ (z := 1) one_ne_zero
  have h1 : Phase.atPhase n θ 1 = 1 := by
    unfold Phase.atPhase
    simpa [eval₂_at_apply] using congrArg (fun r : ℝ => (r : ℂ)) (Phase.eval_one n θ)
  simp [h1] at h
  norm_num [highGainPolynomial, eval_map, h]

/-- Each disc about a limiting pole contains a pole at every sufficiently large gain.
The conclusion applies to each limiting location, even when it is a repeated root. -/
theorem finite_poles_near_limit (n d : ℕ) (θ : ℝ) {z : ℂ}
    (hz : (highGainPolynomial n d θ).eval z = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℝ in atTop, ∃ w : ℂ, (chainClosed n d θ q).eval w = 0 ∧ ‖z-w‖ < ε := by
  let c := 1 + ‖(1:ℂ)-z‖/ε
  have hc : 1 ≤ c := by dsimp [c]; linarith [div_nonneg (norm_nonneg (1-z)) he.le]
  have Cpos : 0 < c^(n+d+1) := pow_pos (by linarith) _
  have hlim := (highGain_eval n d θ z).norm
  rw [hz, norm_zero] at hlim
  have hsmall := hlim.eventually (gt_mem_nhds (one_div_pos.mpr Cpos))
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with q hq hqpos
  let p := C ((q:ℂ)⁻¹) * chainClosed n d θ q
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hone : p.eval 1 = 1 := by
    dsimp [p]
    rw [highGain_normalized hqpos.ne', eval_add, eval_mul, eval_C]
    simp [highGain_at_one]
  by_contra! hnone
  have hd : ∀ r ∈ p.roots, ε ≤ ‖z-r‖ := by
    intro r hr
    have hh := isRoot_of_mem_roots hr
    apply hnone r
    simpa [p, IsRoot, hqc] using hh
  have hb := polynomial_distance_ratio (b := 1) he hd
  rw [hone, norm_one] at hb
  have hcard := normalized_degree_le n d θ hqpos.ne'
  have hbound := hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hcard) (norm_nonneg _))
  have small : ‖p.eval z‖ * c^(n+d+1) < 1 := (lt_div_iff₀ Cpos).mp hq
  linarith

/-- At zero phase there is a strictly positive limiting pole below one. -/
theorem positive_residual_pole {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (highGainPolynomial n d 0).eval (r : ℂ) = 0 := by
  let f : ℝ[X] := 2 * X^(n+d) - Phase.zNumerator n 0
  have h0 : f.eval 0 < 0 := by
    have hc : (Phase.zNumerator n 0).eval 0 = 1 / (n.factorial : ℝ) := by
      rw [← coeff_zero_eq_eval_zero]
      simp [Phase.zNumerator, coeff_reflect, revAt_zero, phase_top]
    simp [f, hc, zero_pow (show n+d ≠ 0 by omega)]
    positivity
  have h1 : 0 < f.eval 1 := by
    have h := Phase.eval_zNumerator n 0 (z := 1) one_ne_zero
    have hu : Phase.atPhase n 0 1 = 1 := by
      unfold Phase.atPhase
      simpa [eval₂_at_apply] using congrArg (fun r : ℝ => (r : ℂ)) (Phase.eval_one n 0)
    simp [hu] at h
    norm_num [f, h]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo zero_le_one f.continuousOn ⟨h0,h1⟩
  refine ⟨r, hr.1, hr.2, ?_⟩
  have hfc := congrArg (fun t : ℝ => (t : ℂ)) hfr
  simp only [f, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hfc
  simp only [highGainPolynomial, eval_mul, eval_X, eval_sub, eval_ofNat, eval_pow,
    eval_map, eval₂_at_apply, Complex.ofRealHom]
  have hmap := eval₂_at_apply (p := Phase.zNumerator n 0) (algebraMap ℝ ℂ) r
  change (Phase.zNumerator n 0).eval₂ (algebraMap ℝ ℂ) (r : ℂ) = (((Phase.zNumerator n 0).eval r : ℝ) : ℂ) at hmap
  rw [hmap, hfc, mul_zero]

/-- At fixed order and delay, increasing the gain cannot drive all poles to zero. -/
theorem highGain_speed_floor {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ q : ℝ in atTop,
      ∃ w : ℂ, (chainClosed n d 0 q).eval w = 0 ∧ a < ‖w‖ := by
  obtain ⟨r, hr, _, hroot⟩ := positive_residual_pole hn d
  refine ⟨r/2, by positivity, ?_⟩
  filter_upwards [finite_poles_near_limit n d 0 hroot (half_pos hr)] with q hq
  obtain ⟨w, hw, hnear⟩ := hq
  refine ⟨w, hw, ?_⟩
  have hd := norm_sub_norm_le (r : ℂ) w
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hd
  linarith

end Joint.Chain
end
end CombinedSource101

/-! Source module Joint.JordanCoordinates -/
section CombinedSource102

/-! A change of basis on the stored Taylor coefficients takes the actual
uncorrected observer-error matrix to one standard Jordan block. -/
noncomputable section
namespace Joint.Frame
open Module
open Matrix Polynomial Joint.Chain

def jordanColumn {n : ℕ} (h : ℂ) (j : Fin n) (i : Fin n) : ℂ :=
  (jordanVector h j.val).coeff i

theorem free_jordanColumn {n : ℕ} {h : ℂ} (hh : h ≠ 0) (j : Fin n) :
    free (jordanColumn h j) = jordanVector h j.val := by
  apply free_recovers
  apply mem_degreeLT.mpr
  rw [jordanVector_degree hh]
  exact WithBot.coe_lt_coe.mpr j.isLt

theorem jordanColumn_independent {h : ℂ} (hh : h ≠ 0) (n : ℕ) :
    LinearIndependent ℂ (jordanColumn (n:=n) h) := by
  let f := (degreeLT ℂ n).subtype.comp (degreeLTEquiv ℂ n).symm.toLinearMap
  apply LinearIndependent.of_comp f
  change LinearIndependent ℂ (fun j : Fin n => free (jordanColumn h j))
  simpa only [free_jordanColumn hh] using jordanVector_independent hh n

def jordanBasis (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    Basis (Fin (n+1)) ℂ (Fin (n+1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (jordanColumn_independent hh (n+1))
    (Module.finrank_fintype_fun_eq_card ℂ).symm

theorem jordanBasis_apply (n : ℕ) {h : ℂ} (hh : h ≠ 0) (j : Fin (n+1)) :
    jordanBasis n hh j = jordanColumn h j :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

def unitJordan (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (if j=i then 1 else 0) + (if i.val+1=j.val then 1 else 0)

private theorem free_inj {n : ℕ} {x y : Fin n → ℂ} (he : free x = free y) : x=y := by
  ext i
  simpa only [free_coeff] using congrArg (fun p : ℂ[X] => p.coeff i) he

theorem uncorrected_matrix_in_basis (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    LinearMap.toMatrix (jordanBasis n hh) (jordanBasis n hh)
      (observerErrorMatrix h (0 : Fin (n+1) → ℂ)).mulVecLin = unitJordan (n+1) := by
  let b := jordanBasis n hh
  let M := observerErrorMatrix h (0 : Fin (n+1) → ℂ)
  have he (v : Fin (n+1) → ℂ) : free (M *ᵥ v) = freeShift h (free v) := by
    simpa [M,Joint.Chain.errorTick] using observerErrorMatrix_action (Nat.succ_pos n) h 0 v
  have hb (j : Fin (n+1)) : free (b j) = jordanVector h j.val := by
    rw [show b j = jordanColumn h j from jordanBasis_apply n hh j, free_jordanColumn hh]
  have h0 : M *ᵥ b 0 = b 0 := by
    apply free_inj
    rw [he,hb]
    simp [jordanVector_zero,freeShift]
  have hs (j : Fin n) : M *ᵥ b j.succ = b j.succ+b j.castSucc := by
    apply free_inj
    rw [he,free_add,hb,hb]
    exact jordanVector_step hh j.val
  change LinearMap.toMatrix b b M.mulVecLin = _
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [h0,Basis.repr_self]
    simp [unitJordan,Finsupp.single_apply,eq_comm]
  · rw [hs,map_add,Basis.repr_self,Basis.repr_self]
    simp only [Finsupp.add_apply,Finsupp.single_apply,unitJordan,Fin.val_succ,Nat.add_right_cancel_iff]
    congr 1
    exact if_congr (by simp [Fin.ext_iff,eq_comm]) rfl rfl

/-- Two-sided invertible change of coordinates, on the actual finite matrix. -/
theorem uncorrected_matrix_similar (n : ℕ) {h : ℂ} (hh : h ≠ 0) :
    ∃ P Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ, P*Q=1 ∧ Q*P=1 ∧
      Q * observerErrorMatrix h (0 : Fin (n+1) → ℂ) * P = unitJordan (n+1) := by
  let s := Pi.basisFun ℂ (Fin (n+1))
  let b := jordanBasis n hh
  let M := observerErrorMatrix h (0 : Fin (n+1) → ℂ)
  refine ⟨s.toMatrix b, b.toMatrix s, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have hstd : LinearMap.toMatrix s s M.mulVecLin = M := by
    ext i j
    rw [LinearMap.toMatrix_apply,Matrix.mulVecLin_apply]
    simp [s,Pi.basisFun_apply,Matrix.mulVec_single_one]
  change b.toMatrix s * M * s.toMatrix b = _
  rw [← hstd, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact uncorrected_matrix_in_basis n hh

end Joint.Frame
end
end CombinedSource102

/-! Source module Joint.PhaseEndpoints -/
section CombinedSource103

namespace Joint.Phase

noncomputable section

/-- Highest coefficient, including the case in which it vanishes. -/
theorem top_coeff (n : ℕ) (θ : ℝ) :
    (numerator n θ).coeff n = (1-θ)^n/(n.factorial:ℝ) := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    rw [coeff_succ_succ, ih, coeff_above n θ (n+1) (by omega), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem no_boundary_feedthrough (n : ℕ) (hn : 0 < n) : (numerator n 0).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_zero_succ]; ring

theorem no_unit_root (n : ℕ) (θ : ℝ) : ¬ (numerator n θ).IsRoot 1 := by
  simp [Polynomial.IsRoot, eval_one]

/-- Supremum over all actual frequencies at a fixed real sampling phase. -/
def phaseHinf (n : ℕ) (θ q : ℝ) : ℝ :=
  sSup ((fun s : ℂ => ‖gain n θ q s‖) '' Metric.sphere 0 1)

theorem phaseHinf_le (n : ℕ) {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < q) :
    phaseHinf n θ q ≤ q/(2*q-2^(n+1)) := by
  apply csSup_le
  · exact ⟨_, ⟨1,by simp,rfl⟩⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact gain_bound hθ hθ' hq (by simpa [Metric.mem_sphere, dist_zero_right] using le_of_eq hs)

theorem phaseHinf_lt_one (n : ℕ) {θ q : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hq : (2:ℝ)^(n+1) < q) :
    phaseHinf n θ q < 1 := by
  have hp : (0:ℝ) < 2^(n+1) := by positivity
  apply lt_of_le_of_lt (phaseHinf_le n hθ hθ' hq)
  rw [div_lt_one (by linarith)]; linarith

end
end Joint.Phase
end CombinedSource103

/-! Source module Joint.SignalEnergy -/
section CombinedSource104

/-! The boundary gain bound for stable scalar impulse responses, on actual
square-summable input and output sequences. Nonnegative-time signals are
represented by zero extension to the integers. -/
noncomputable section
namespace Joint.SignalEnergy
open MeasureTheory AddCircle Filter
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev TimeCircle := AddCircle (1 : ℝ)
abbrev circleMeasure := @haarAddCircle (1 : ℝ) _
abbrev CircleL2 := Lp ℂ 2 circleMeasure

/-- On the circle variable represents one unit of delay. -/
def response (h : ℕ → ℂ) : C(TimeCircle, ℂ) :=
  ∑' j : ℕ, h j • fourier (j : ℤ)

theorem response_apply (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) (t : TimeCircle) :
    response h t = ∑' j : ℕ, h j * fourier (j : ℤ) t := by
  have hs : Summable (fun j : ℕ => h j • (fourier (j : ℤ) : C(TimeCircle, ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using hh
  exact ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).tsum_eq.symm

private theorem frequency_coeff_convolution (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖))
    (f : CircleL2) (k : ℤ) :
    fourierCoeff (fun t => response h t * f t) k =
      ∑' j : ℕ, h j * fourierCoeff f (k - j) := by
  let F (j : ℕ) (t : TimeCircle) := h j * (fourier (-(k - j)) t * f t)
  have hn (i : ℤ) (t : TimeCircle) : ‖fourier i t‖ = 1 := Circle.norm_coe _
  have hnorm (j : ℕ) (t : TimeCircle) : ‖F j t‖ = ‖h j‖ * ‖f t‖ := by
    simp [F, norm_mul, hn]
  have hi (j : ℕ) : Integrable (F j) circleMeasure := by
    apply Integrable.const_mul
    apply (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp f)).bdd_mul
    · exact (fourier (-(k - j)) : C(TimeCircle, ℂ)).continuous.aestronglyMeasurable
    · exact ⟨1, fun t => (hn _ t).le⟩
  have hs : Summable (fun j => ∫ t, ‖F j t‖ ∂circleMeasure) := by
    simpa only [hnorm, integral_const_mul] using hh.mul_right (∫ t, ‖f t‖ ∂circleMeasure)
  have hI (j : ℕ) : (∫ t, F j t ∂circleMeasure) = h j * fourierCoeff f (k - j) := by
    simp only [F, integral_const_mul, fourierCoeff, smul_eq_mul]
  calc
    fourierCoeff (fun t => response h t * f t) k =
        ∫ t, ∑' j : ℕ, F j t ∂circleMeasure := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [smul_eq_mul, response_apply h hh, ← tsum_mul_right, ← tsum_mul_left]
      apply tsum_congr
      intro j
      have hk : -(k - (j : ℤ)) = -k + j := by omega
      simp only [F, hk, fourier_add]
      ring
    _ = ∑' j : ℕ, ∫ t, F j t ∂circleMeasure :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by simp only [hI]

/-- Parseval transfers the uniform circle bound to the induced sequence gain.
The output is identified coefficient by coefficient with the causal convolution. -/
theorem convolution_l2_bound (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖))
    {M : ℝ} (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x : ℓ²(ℤ, ℂ)) :
    ∃ y : ℓ²(ℤ, ℂ), (∀ k : ℤ, y k = ∑' j : ℕ, h j * x (k - j)) ∧ ‖y‖ ≤ M * ‖x‖ := by
  let f : CircleL2 := fourierBasis.repr.symm x
  have hx : fourierBasis.repr f = x := fourierBasis.repr.apply_symm_apply x
  have hp (t : TimeCircle) : ‖response h t * f t‖ ≤ M * ‖f t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  have hm : MemLp (fun t => response h t * f t) 2 circleMeasure :=
    (Lp.memLp f).of_le_mul ((response h).continuous.aestronglyMeasurable.mul
      (Lp.memLp f).1) (ae_of_all _ hp)
  let g : CircleL2 := hm.toLp _
  have hg : (fun t => g t) =ᵐ[circleMeasure] (fun t => response h t * f t) := hm.coeFn_toLp
  refine ⟨fourierBasis.repr g, ?_, ?_⟩
  · intro k
    rw [fourierBasis_repr]
    have he : fourierCoeff g k = fourierCoeff (fun t => response h t * f t) k := by
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      rw [ht]
    rw [he, frequency_coeff_convolution h hh f k]
    apply tsum_congr
    intro j
    rw [← fourierBasis_repr, hx]
  · rw [LinearIsometryEquiv.norm_map, ← hx, LinearIsometryEquiv.norm_map]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hg] with t ht
    rw [ht]
    exact hp t

/-- For input at rest before time zero the output is causal. Each sample is
a finite convolution, so this is also the ordinary one-sided ℓ² bound. -/
theorem causal_convolution_l2_bound (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖))
    {M : ℝ} (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x : ℓ²(ℤ, ℂ))
    (hzero : ∀ k : ℤ, k < 0 → x k = 0) :
    ∃ y : ℓ²(ℤ, ℂ), (∀ k : ℤ, k < 0 → y k = 0) ∧
      (∀ k : ℕ, y k = ∑ j ∈ Finset.range (k+1), h j * x ((k : ℤ) - j)) ∧
      ‖y‖ ≤ M * ‖x‖ := by
  obtain ⟨y, hy, hnorm⟩ := convolution_l2_bound h hh hM x
  refine ⟨y, ?_, ?_, hnorm⟩
  · intro k hk
    rw [hy]
    have hz (j : ℕ) : h j * x (k - j) = 0 := by rw [hzero _ (by omega), mul_zero]
    simp only [hz, tsum_zero]
  · intro k
    rw [hy]
    apply tsum_eq_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hzero _ (by omega), mul_zero]

end Joint.SignalEnergy
end
end CombinedSource104

/-! Source module Joint.SignalState -/
section CombinedSource105

/-! Identification of the Fourier symbol of a Schur state realization with
its physical resolvent transfer on the unit circle. -/
noncomputable section
namespace Joint.SignalEnergy
open Article15 Matrix AddCircle
open scoped Matrix

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def outputMap (C : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, C i • ContinuousLinearMap.proj i

private theorem outputMap_apply (C v : ι → ℂ) : outputMap C v = dotProduct C v := by
  simp [outputMap, dotProduct, smul_eq_mul]

/-- Impulse response, including the direct term. -/
def stateImpulse (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ) : ℕ → ℂ
  | 0 => D
  | k + 1 => dotProduct C ((A ^ k) *ᵥ B)

theorem state_vector_summable (A : Matrix ι ι ℂ) (B : ι → ℂ)
    (hA : SchurStable A.charpoly) :
    Summable (fun k : ℕ => ‖(A ^ k) *ᵥ B‖) := by
  obtain ⟨K,q,hK,hq,hq1,hdecay⟩ := state_exponential_of_charpoly_schur A hA
  have hs := (summable_geometric_of_lt_one hq.le hq1).mul_left (K * ‖B‖)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ K * q ^ k * ‖B‖ := hdecay B k i
    _ = _ := by ring

theorem stateImpulse_summable (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (hA : SchurStable A.charpoly) :
    Summable (fun k : ℕ => ‖stateImpulse A B C D k‖) := by
  apply (summable_nat_add_iff 1).mp
  have hs := (state_vector_summable A B hA).mul_left ‖outputMap C‖
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  change ‖dotProduct C ((A ^ k) *ᵥ B)‖ ≤ _
  rw [← outputMap_apply]
  exact (outputMap C).le_opNorm _

private theorem fourier_nat (j : ℕ) (t : TimeCircle) :
    fourier (j : ℤ) t = (fourier 1 t) ^ j := by
  induction j with
  | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- Exact frequency response of the Schur-state impulse at every unit frequency. -/
theorem stateImpulse_response (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (hA : SchurStable A.charpoly) (t : TimeCircle) :
    response (stateImpulse A B C D) t = matrixTransfer A B C D (fourier 1 t)⁻¹ := by
  let w : ℂ := fourier 1 t
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  let v (k : ℕ) : ι → ℂ := w ^ k • ((A ^ k) *ᵥ B)
  have hsv : Summable v := by
    apply Summable.of_norm
    simpa only [v, norm_smul, norm_pow, hw, one_pow, one_mul] using state_vector_summable A B hA
  let V := ∑' k : ℕ, v k
  let F : (ι → ℂ) →L[ℂ] (ι → ℂ) := w • A.mulVecLin.toContinuousLinearMap
  have hF (y : ι → ℂ) : F y = w • (A *ᵥ y) := rfl
  have hsuc (k : ℕ) : v (k+1) = F (v k) := by
    rw [hF]
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul,
      ← pow_succ', ← pow_succ]
  have hV : V = B + w • (A *ᵥ V) := by
    calc
      V = v 0 + ∑' k : ℕ, v (k+1) := hsv.tsum_eq_zero_add
      _ = v 0 + F V := by rw [show (fun k : ℕ => v (k+1)) = (fun k : ℕ => F (v k)) from funext hsuc, (F.hasSum hsv.hasSum).tsum_eq]
      _ = _ := by simp only [hF, v, pow_zero, Matrix.one_mulVec, one_smul]
  let P := w⁻¹ • (1 : Matrix ι ι ℂ) - A
  have hp : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    change (w⁻¹ • (1 : Matrix ι ι ℂ) - A).det ≠ 0
    rw [← charpoly_eval]
    exact C2.GeneralBoundary.boundaryFree_of_schur hA w⁻¹ (by rw [norm_inv, hw, inv_one])
  have heq : P *ᵥ (w • V) = B := by
    simp only [P, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hw0, one_smul]
    exact sub_eq_iff_eq_add.mpr hV
  have hinv : P⁻¹ *ᵥ B = w • V := by
    rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hp, Matrix.one_mulVec]
  have hi := stateImpulse_summable A B C D hA
  have hh : Summable (fun k : ℕ => stateImpulse A B C D k * fourier (k : ℤ) t) := by
    apply Summable.of_norm
    simpa only [norm_mul, show ∀ k : ℕ, ‖fourier (k : ℤ) t‖ = 1 from fun _ => Circle.norm_coe _,
      mul_one] using hi
  rw [response_apply _ hi, hh.tsum_eq_zero_add]
  have hterm (k : ℕ) : stateImpulse A B C D (k+1) * fourier ((k+1 : ℕ) : ℤ) t =
      w * outputMap C (v k) := by
    rw [fourier_nat]
    change dotProduct C ((A ^ k) *ᵥ B) * w ^ (k+1) = _
    simp only [v, map_smul, smul_eq_mul, outputMap_apply, pow_succ]
    ring
  simp only [Nat.cast_zero, fourier_zero, mul_one, hterm, tsum_mul_left,
    ← (outputMap C).map_tsum hsv]
  change D + w * outputMap C V = dotProduct C (P⁻¹ *ᵥ B) + D
  rw [hinv, dotProduct_smul, smul_eq_mul, outputMap_apply, add_comm]

/-- A unit-circle bound on the actual matrix resolvent bounds the energy of
its zero-state causal convolution for arbitrary square-summable inputs. -/
theorem stateTransfer_l2_bound (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (hA : SchurStable A.charpoly) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖matrixTransfer A B C D z‖ ≤ M)
    (x : ℓ²(ℤ, ℂ)) (hx : ∀ k : ℤ, k < 0 → x k = 0) :
    ∃ y : ℓ²(ℤ, ℂ), (∀ k : ℤ, k < 0 → y k = 0) ∧
      (∀ k : ℕ, y k = ∑ j ∈ Finset.range (k+1),
        stateImpulse A B C D j * x ((k : ℤ) - j)) ∧ ‖y‖ ≤ M * ‖x‖ := by
  apply causal_convolution_l2_bound _ (stateImpulse_summable A B C D hA) _ x hx
  intro t
  rw [stateImpulse_response A B C D hA t]
  apply hM
  rw [norm_inv, show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, inv_one]

/-- Actual zero-state forced trajectory with the manuscript’s input convention. -/
def forcedState (A : Matrix ι ι ℂ) (B : ι → ℂ) (x : ℤ → ℂ) : ℕ → ι → ℂ
  | 0 => 0
  | k+1 => A *ᵥ forcedState A B x k + x k • B

theorem forcedState_formula (A : Matrix ι ι ℂ) (B : ι → ℂ) (x : ℤ → ℂ) (k : ℕ) :
    forcedState A B x k =
      ∑ j ∈ Finset.range k, x ((k : ℤ)-1-j) • ((A ^ j) *ᵥ B) := by
  induction k with
  | zero => simp [forcedState]
  | succ k ih =>
    rw [forcedState, ih, Finset.sum_range_succ']
    simp only [Nat.cast_succ, add_sub_cancel_right, Nat.cast_zero, sub_zero, pow_zero,
      Matrix.one_mulVec, add_left_inj]
    change A.mulVecLin (∑ j ∈ Finset.range k, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    omega

/-- The measured output computed from the state recursion satisfies the ℓ²
bound; no frequency-domain or convolution law is an input to this theorem. -/
theorem forced_output_l2_bound (A : Matrix ι ι ℂ) (B C : ι → ℂ) (D : ℂ)
    (hA : SchurStable A.charpoly) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖matrixTransfer A B C D z‖ ≤ M)
    (x : ℓ²(ℤ, ℂ)) (hx : ∀ k : ℤ, k < 0 → x k = 0) :
    ∃ y : ℓ²(ℤ, ℂ), (∀ k : ℤ, k < 0 → y k = 0) ∧
      (∀ k : ℕ, y k = dotProduct C (forcedState A B x k) + D * x k) ∧
      ‖y‖ ≤ M * ‖x‖ := by
  obtain ⟨y, hz, hconv, hnorm⟩ := stateTransfer_l2_bound A B C D hA hM x hx
  refine ⟨y, hz, ?_, hnorm⟩
  intro k
  rw [hconv, Finset.sum_range_succ', forcedState_formula, ← outputMap_apply, map_sum]
  simp only [stateImpulse, Nat.cast_zero, sub_zero, add_left_inj, Nat.cast_succ, map_smul,
    smul_eq_mul, outputMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (k : ℤ)-(j+1) = k-1-j by omega, mul_comm]

end Joint.SignalEnergy
end
end CombinedSource105

/-! Source module Joint.ReferenceIO -/
section CombinedSource106

/-! Zero-state reference-to-measurement and reference-to-command stability
of the original, uncorrected single-rate loop, including direct delay zero.
The forcing preserves exact plant/model synchronization even when the
unforced mismatch block is unstable. -/
noncomputable section
namespace Joint.SignalEnergy
open Matrix Article15
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem forcedState_bounded (A : Matrix ι ι ℂ) (B : ι → ℂ) (hA : SchurStable A.charpoly) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (r : ℤ → ℂ) (M : ℝ), 0 ≤ M → (∀ k : ℕ, ‖r k‖ ≤ M) →
      ∀ k : ℕ, ‖forcedState A B r k‖ ≤ G*M := by
  let G := ∑' j : ℕ, ‖(A^j) *ᵥ B‖
  refine ⟨G, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro r M hM hr k
  rw [forcedState_formula]
  calc
    _ ≤ ∑ j ∈ Finset.range k, ‖r ((k:ℤ)-1-j) • ((A^j) *ᵥ B)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, ‖(A^j) *ᵥ B‖ * M := by
      apply Finset.sum_le_sum
      intro j hj
      have ht := Finset.mem_range.mp hj
      rw [norm_smul, mul_comm, show (k:ℤ)-1-(j:ℤ) = ((k-1-j : ℕ):ℤ) by omega]
      exact mul_le_mul_of_nonneg_left (hr _) (norm_nonneg _)
    _ = _ := Finset.sum_mul .. |>.symm
    _ ≤ G*M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact (state_vector_summable A B hA).sum_le_tsum _ (fun _ _ => norm_nonneg _)

end Joint.SignalEnergy

namespace Joint.Frame
open Matrix Article15 Joint.Chain Joint.SignalEnergy
variable {n : ℕ}

def inputGain (β γ : ℂ) : ℂ := β/(1+2*β*γ)

def referenceCommand {d : ℕ} (β γ : ℂ) (r : ℂ) (x : State n d) : ℂ :=
  slowCommand β γ (ctrl x) (r+delayed d x) (modelReadout n (free (plant x) - free (err x)))

theorem referenceCommand_eq {d : ℕ} (β γ : ℂ) (r : ℂ) (x : State n d) :
    referenceCommand β γ r x = command β γ x + inputGain β γ*r := by
  unfold referenceCommand command slowCommand inputGain
  ring

def referenceTrajectory (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ)
    (r : ℤ → ℂ) : ℕ → State n d :=
  forcedState (matrix d E 1 β γ 0) (inputGain β γ • drive n d β γ 0) r

theorem reference_step (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ)
    (r : ℤ → ℂ) (k : ℕ) :
    let x := referenceTrajectory d E β γ r k
    let u := referenceCommand β γ (r k) x
    referenceTrajectory d E β γ r (k+1) =
      Sum.elim (Sum.elim (E.mulVec (err x)) (Sum.elim
        (fun i : Fin n => (held n (γ/n.factorial) u 1 (free (plant x))).coeff i)
        (fun _ => u/β)))
        (insert (phaseOutput n (γ/n.factorial) u 0 (free (plant x))) (cells x)) := by
  dsimp only
  let x := referenceTrajectory d E β γ r k
  change (matrix d E 1 β γ 0) *ᵥ x + r k • (inputGain β γ • drive n d β γ 0) = _
  rw [closed_eq_base_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have he : driveCol n d β γ 0 *ᵥ commandRow n d β γ *ᵥ x =
      command β γ x • drive n d β γ 0 := by
    ext i
    change ∑ j : Unit, _ = _
    simp [driveCol, commandRow_apply, smul_eq_mul, mul_comm]
  rw [he, add_assoc, smul_smul, ← add_smul, mul_comm (r k), ←referenceCommand_eq,
    forced_drive_action, pow_one]

theorem reference_zero_mismatch (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ)
    (r : ℤ → ℂ) (k : ℕ) : err (referenceTrajectory d E β γ r k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reference_step]
    change E *ᵥ err (referenceTrajectory d E β γ r k) = 0
    rw [ih, Matrix.mulVec_zero]

theorem reference_independent_mismatch (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (β γ : ℂ)
    (r : ℤ → ℂ) (k : ℕ) :
    referenceTrajectory d E β γ r k = referenceTrajectory d 0 β γ r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reference_step, reference_step]
    simp only [ih, reference_zero_mismatch, Matrix.mulVec_zero, Matrix.zero_mulVec]

private theorem delayed_bound {d : ℕ} (hn : 0 < n) (x : State n d) :
    ‖delayed d x‖ ≤ ‖x‖ := by
  cases d with
  | zero =>
    change ‖(free (plant x)).eval 0‖ ≤ _
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have he := free_coeff (plant x) (⟨0,hn⟩ : Fin n)
    rw [he]
    exact norm_le_pi_norm x _
  | succ d => exact norm_le_pi_norm x _

private theorem command_bound {d : ℕ} (β γ : ℂ) (x : State n d) :
    ‖command β γ x‖ ≤ (∑ j, ‖commandRow n d β γ () j‖)*‖x‖ := by
  rw [← commandRow_apply]
  change ‖∑ j, commandRow n d β γ () j * x j‖ ≤ _
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)))

/-- Corollary 4.1(i). The two original zero-state maps carry every bounded
reference into bounded measured outputs and held commands for each fixed d.
E may be the uncorrected physical mismatch matrix with its unit modes. -/
theorem reference_outputs_bibo (hn : 0 < n) (d : ℕ) (E : Matrix (Fin n) (Fin n) ℂ)
    {β γ : ℝ} (hβ : 0 < β) (hq : (2:ℝ)^(n+1) < β*γ) :
    ∃ Gy Gu : ℝ, 0 ≤ Gy ∧ 0 ≤ Gu ∧ ∀ (r : ℤ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ k : ℕ, ‖r k‖ ≤ M) → ∀ k : ℕ,
      let x := referenceTrajectory d E β γ r k
      ‖delayed d x‖ ≤ Gy*M ∧ ‖referenceCommand β γ (r k) x‖ ≤ Gu*M := by
  let Z : Matrix (Fin n) (Fin n) ℂ := 0
  have hZ : SchurStable Z.charpoly := by
    intro w hw
    by_contra! h
    have hz : w ≠ 0 := by intro he; rw [he, norm_zero] at h; linarith
    have hp : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - Z).det ≠ 0 := by
      simp [Z, Matrix.det_smul, hz]
    exact hp (by simpa [← charpoly_eval] using hw)
  have hc := matrix_schur (ν:=d) hn (m:=1) (by decide) Z hZ hβ
    (θ:=0) (by norm_num) (by norm_num) hq (fun _ => rfl)
  obtain ⟨G,hG,hbound⟩ := forcedState_bounded _ (inputGain β γ • drive n d β γ 0) hc
  let L := ∑ j, ‖commandRow n d β γ () j‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨G, L*G+‖inputGain β γ‖, hG, by positivity, ?_⟩
  intro r M hM hr k
  dsimp only
  rw [reference_independent_mismatch d E]
  have hv := hbound r M hM hr k
  let x := referenceTrajectory d Z β γ r k
  change ‖x‖ ≤ G*M at hv
  refine ⟨(delayed_bound hn x).trans hv, ?_⟩
  change ‖referenceCommand β γ (r k) x‖ ≤ _
  rw [referenceCommand_eq]
  calc
    _ ≤ ‖command β γ x‖ + ‖inputGain β γ * r k‖ := norm_add_le _ _
    _ ≤ L*(G*M)+‖inputGain β γ‖*M := by
      rw [norm_mul]
      exact add_le_add ((command_bound _ _ x).trans (mul_le_mul_of_nonneg_left hv hL))
        (mul_le_mul_of_nonneg_left (hr k) (norm_nonneg _))
    _ = _ := by ring

end Joint.Frame
end
end CombinedSource106

/-! Source module Joint.ReferenceTransfer -/
section CombinedSource107

/-! The two zero-state reference transfer functions and their DC gains in
the single-rate corollary. Transfer equalities are polynomial identities,
so removable singularities of intermediate plant formulas cause no losses. -/
noncomputable section
namespace Joint.Frame
open Matrix Polynomial Joint.Chain Article15

def measuredIndex {n : ℕ} (hn : 0 < n) : (d : ℕ) → Index n d
  | 0 => .inl (.inr (.inl ⟨0, hn⟩))
  | d+1 => .inr (Fin.last d)

theorem measuredIndex_apply {n d : ℕ} (hn : 0 < n) (x : State n d) :
    delayed d x = x (measuredIndex hn d) := by
  cases d with
  | zero =>
    change (free (plant x)).eval 0 = _
    rw [← coeff_zero_eq_eval_zero]
    exact free_coeff (plant x) (⟨0,hn⟩ : Fin n)
  | succ d => rfl

def measuredRow {n : ℕ} (hn : 0 < n) (d : ℕ) : Matrix Unit (Index n d) ℂ :=
  fun _ => Pi.single (measuredIndex hn d) 1

def referenceColumn (n d : ℕ) (β γ : ℂ) : Matrix (Index n d) Unit ℂ :=
  fun i _ => (inputGain β γ • drive n d β γ 0) i

def referenceYnum (n : ℕ) (q : ℝ) : ℂ[X] :=
  C (q:ℂ)*X*(Joint.Phase.zNumerator n 0).map (algebraMap ℝ ℂ)
def referenceUnum (n d : ℕ) (β : ℝ) : ℂ[X] := C (β:ℂ)*X^(d+1)*(X-1)^n

private theorem cleared_reference_mode {n d : ℕ} (hn : 0 < n) {β γ : ℝ} (hb : (β:ℂ) ≠ 0)
    (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (x : State n d)
    (H : z • x = matrix d (0 : Matrix (Fin n) (Fin n) ℂ) 1 β γ 0 *ᵥ x +
       inputGain β γ • drive n d β γ 0) :
    (chainClosed n d 0 (β*γ)).eval z * delayed d x = (referenceYnum n (β*γ)).eval z ∧
    (chainClosed n d 0 (β*γ)).eval z * referenceCommand β γ 1 x = (referenceUnum n d β).eval z := by
  let u := referenceCommand β γ 1 x
  let y := delayed d x
  let p := free (plant x)
  have hstep : z • x = base d (0 : Matrix (Fin n) (Fin n) ℂ) 1 0 *ᵥ x + u • drive n d β γ 0 := by
    rw [closed_eq_base_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at H
    have hu : driveCol n d β γ 0 *ᵥ commandRow n d β γ *ᵥ x = command β γ x • drive n d β γ 0 := by
      ext i
      change ∑ j : Unit, _ = _
      simp [driveCol, commandRow_apply, smul_eq_mul, mul_comm]
    simpa only [hu,add_assoc, ← add_smul, u, referenceCommand_eq, mul_one] using H
  rw [forced_drive_action, pow_one, Matrix.zero_mulVec] at hstep
  have he : err x = 0 := by
    ext i
    exact (mul_eq_zero.mp (show z*err x i=0 from congrFun hstep (.inl (.inl i)))).resolve_left hz
  have hv : z • plant x = (fun i : Fin n => (held n ((γ:ℂ)/n.factorial) u 1 p).coeff i) :=
    funext fun i => congrFun hstep (.inl (.inr (.inl i)))
  have hp := congrArg free hv
  rw [free_recovers (held_mem hn _ _ _),free_smul,smul_eq_C_mul] at hp
  have hc : z*ctrl x=u/(β:ℂ) := congrFun hstep (.inl (.inr (.inr ())))
  have hcmd : u = (β:ℂ)*(ctrl x+(1+y)-2*(modelReadout n p+(γ:ℂ)*u)) := by
    apply (slowCommand_unique hden).mpr
    simp [u,referenceCommand,he,free_zero,y,p]
  have hcell (i : Fin d) : z*cells x i =
      insert (phaseOutput n ((γ:ℂ)/n.factorial) u 0 p) (cells x) i :=
    congrFun hstep (.inr i)
  have hy : z^d*y = phaseOutput n ((γ:ℂ)/n.factorial) u 0 p := by
    cases d with
    | zero => simp [y,delayed,phaseOutput,p,zero_pow hn.ne']
    | succ k =>
      apply Joint.CellModes.last_cell
      · simpa [insert] using hcell 0
      · intro i; simpa [insert,Fin.val_succ] using hcell i.succ
  let N := ((Joint.Phase.zNumerator n 0).map (algebraMap ℝ ℂ)).eval z
  let D := ((Joint.Phase.zDen n (β*γ)).map (algebraMap ℝ ℂ)).eval z
  let a := (z-1)^n
  have hD : D*u=(β:ℂ)*z*a*(1+y) := open_command_response hb (free_natDegree hn _).le hz hz1 hp hc hcmd
  have hP : a*(z^d*y)=(γ:ℂ)*u*N := by
    have hphys := physical_mode_output 0 (free_natDegree hn (plant x)).le hz hz1 hp
    have ha : a=z^n*(1-z⁻¹)^n := by dsimp [a]; rw [← mul_pow]; congr 1; field_simp
    dsimp only [N]
    rw [hy,ha,eval_map,Joint.Phase.eval_zNumerator _ _ hz]
    dsimp only [p]
    simp only [Complex.ofReal_zero] at hphys
    linear_combination z^n*hphys
  have ha0 : a≠0 := pow_ne_zero _ (sub_ne_zero.mpr hz1)
  have hY : (z^d*D-((β:ℂ)*γ)*z*N)*y = ((β:ℂ)*γ)*z*N := by
    apply mul_left_cancel₀ ha0
    linear_combination D*hP + (γ:ℂ)*N*hD
  have hU : (z^d*D-((β:ℂ)*γ)*z*N)*u = (β:ℂ)*z^(d+1)*a := by
    rw [pow_succ]
    linear_combination z^d*hD + (β:ℂ)*z*hP
  simpa only [chainClosed,referenceYnum,referenceUnum,eval_sub,eval_mul,eval_pow,eval_X,
    eval_C,Complex.ofReal_mul,eval_one,D,N,a,u,y] using And.intro hY hU

/-- Cleared transfer functions of the realized reference response. A zero
observer block may be used for zero initial state by reference_independent_mismatch. -/
theorem reference_transfer_identities {n d : ℕ} (hn : 0 < n) {β γ : ℝ}
    (hb : (β:ℂ) ≠ 0) (hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0) :
    let A := matrix d (0 : Matrix (Fin n) (Fin n) ℂ) 1 β γ 0
    let B := referenceColumn n d β γ
    let P := chainClosed n d 0 (β*γ)
    phaseNumerator A B (measuredRow hn d) 0 * P = A.charpoly * referenceYnum n (β*γ) ∧
    phaseNumerator A B (commandRow n d β γ) (fun _ _ => inputGain β γ) * P =
      A.charpoly * referenceUnum n d β := by
  dsimp only
  let A := matrix d (0 : Matrix (Fin n) (Fin n) ℂ) 1 β γ 0
  let B := referenceColumn n d β γ
  let P := chainClosed n d 0 (β*γ)
  let Y := phaseNumerator A B (measuredRow hn d) 0
  let U := phaseNumerator A B (commandRow n d β γ) (fun _ _ => inputGain β γ)
  change Y*P = _ ∧ U*P = _
  have aux (z : ℂ) (hz : z≠0) (hz1 : z≠1) (hA : A.charpoly.eval z ≠ 0) :
      (Y*P).eval z=(A.charpoly*referenceYnum n (β*γ)).eval z ∧
      (U*P).eval z=(A.charpoly*referenceUnum n d β).eval z := by
    let x := (z • (1 : Matrix (Index n d) (Index n d) ℂ)-A)⁻¹ *ᵥ (fun i => B i ())
    have hh := cleared_reference_mode hn hb hden hz hz1 x (forcing_resolvent_state A _ hA)
    have hY := matrixTransfer_eq_phase_ratio A B (measuredRow hn d) 0 z hA
    have hU := matrixTransfer_eq_phase_ratio A B (commandRow n d β γ) (fun _ _ => inputGain β γ) z hA
    change dotProduct (Pi.single (measuredIndex hn d) 1) x + 0 = Y.eval z / A.charpoly.eval z at hY
    rw [single_dotProduct, one_mul, add_zero, ← measuredIndex_apply hn x] at hY
    change (commandRow n d β γ *ᵥ x) () + inputGain β γ = U.eval z / A.charpoly.eval z at hU
    rw [commandRow_apply, ← mul_one (inputGain β γ), ← referenceCommand_eq] at hU
    rw [eq_div_iff hA] at hY hU
    simp only [eval_mul,←hY,←hU,P]
    constructor
    · linear_combination A.charpoly.eval z*hh.1
    · linear_combination A.charpoly.eval z*hh.2
  have hf : ({0,1} ∪ {z : ℂ | A.charpoly.IsRoot z}).Finite :=
    ((Set.finite_singleton 1).insert 0).union (finite_setOf_isRoot A.charpoly_monic.ne_zero)
  constructor <;> apply Polynomial.eq_of_infinite_eval_eq <;> apply hf.infinite_compl.mono <;> intro z hz
  · exact (aux z (fun h => hz (Or.inl (Or.inl h))) (fun h => hz (Or.inl (Or.inr h)))
      (fun h => hz (Or.inr h))).1
  · exact (aux z (fun h => hz (Or.inl (Or.inl h))) (fun h => hz (Or.inl (Or.inr h)))
      (fun h => hz (Or.inr h))).2

theorem reference_dc {n : ℕ} (hn : 0<n) (d : ℕ) (β q : ℝ) (hq : q ≠ 0) :
    (referenceYnum n q).eval 1 / (chainClosed n d 0 q).eval 1 = 1 ∧
    (referenceUnum n d β).eval 1 / (chainClosed n d 0 q).eval 1 = 0 := by
  have hN : ((Joint.Phase.zNumerator n 0).map (algebraMap ℝ ℂ)).eval 1 = 1 := by
    rw [eval_map,Joint.Phase.eval_zNumerator _ _ one_ne_zero]
    simp only [one_pow,one_mul,inv_one,Joint.Phase.atPhase]
    have he := eval₂_at_apply (p:=Joint.Phase.numerator n 0) (algebraMap ℝ ℂ) 1
    simpa [Joint.Phase.eval_one] using he
  have hD : ((Joint.Phase.zDen n q).map (algebraMap ℝ ℂ)).eval 1=2*(q:ℂ) := by
    simp [Joint.Phase.zDen]
  have hc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  simp [referenceYnum,referenceUnum,chainClosed,hN,hD,zero_pow hn.ne',hc]
  <;> ring_nf <;> simp [hc]

/-- The measured and held DC gains of the actual realized stable state-space
model, using its resolvent at z=1. -/
theorem reference_resolvent_dc {n d : ℕ} (hn : 0 < n) {β γ : ℝ} (hb : 0<β)
    (hq : (2:ℝ)^(n+1)<β*γ) :
    let A := matrix d (0 : Matrix (Fin n) (Fin n) ℂ) 1 β γ 0
    let B := referenceColumn n d β γ
    matrixTransfer A (fun i => B i ()) (measuredRow hn d ()) 0 1 = 1 ∧
    matrixTransfer A (fun i => B i ()) (commandRow n d β γ ()) (inputGain β γ) 1 = 0 := by
  dsimp only
  let Z : Matrix (Fin n) (Fin n) ℂ := 0
  let A := matrix d Z 1 β γ 0
  let B := referenceColumn n d β γ
  let P := chainClosed n d 0 (β*γ)
  have hq0 : 0 < β*γ := lt_trans (by positivity) hq
  have hb' : (β:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hden : 1+2*(β:ℂ)*(γ:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ)+2*β*γ ≠ 0 by nlinarith)
  have hZ : SchurStable Z.charpoly := by
    intro w hw
    by_contra! h
    have hw' : w ≠ 0 := by intro he; rw [he,norm_zero] at h; linarith
    rw [charpoly_eval] at hw
    simpa [Z, Matrix.det_smul, hw'] using hw
  have hS := matrix_schur (ν:=d) hn (m:=1) (by decide) Z hZ hb (θ:=0)
    (by norm_num) (by norm_num) hq (fun _ => rfl)
  have ha : A.charpoly.eval 1 ≠ 0 := C2.GeneralBoundary.boundaryFree_of_schur hS 1 (by simp)
  have hd := reference_dc hn d β (β*γ) hq0.ne'
  have hp : P.eval 1 ≠ 0 := by
    intro he
    have heq : (referenceYnum n (β*γ)).eval 1 / P.eval 1 = 1 := hd.1
    simp [he] at heq
  obtain ⟨hY,hU⟩ := reference_transfer_identities (d:=d) hn hb' hden
  have hY' := congrArg (fun p : ℂ[X] => p.eval 1) hY
  have hU' := congrArg (fun p : ℂ[X] => p.eval 1) hU
  simp only [eval_mul] at hY' hU'
  constructor
  · refine (matrixTransfer_eq_phase_ratio A B (measuredRow hn d) (0 : Matrix Unit Unit ℂ) 1 ha).trans ?_
    apply (div_eq_iff ha).mpr
    apply mul_right_cancel₀ hp
    change _ * P.eval 1 = _
    have hd' := (div_eq_iff hp).mp hd.1
    linear_combination hY' + A.charpoly.eval 1*hd'
  · refine (matrixTransfer_eq_phase_ratio A B (commandRow n d β γ) (fun _ _ => inputGain β γ) 1 ha).trans ?_
    apply (div_eq_iff ha).mpr
    apply mul_right_cancel₀ hp
    change _ * P.eval 1 = _
    have hd' := (div_eq_iff hp).mp hd.2
    linear_combination hU' + A.charpoly.eval 1*hd'

end Joint.Frame
end
end CombinedSource107

/-! Source module Joint.SensorObstruction -/
section CombinedSource108

/-! A fixed scalar delayed-output feedback law cannot stabilize an open
integrator for every whole-frame delay. The logarithmic derivative at one
gives a finite upper bound on the delay of any Schur-stable closure. -/
noncomputable section

namespace Joint.Sensor
open Polynomial Matrix Article15

private theorem pole_contribution {r : ℂ} (hr : ‖r‖ < 1) :
    1 < 2 * (1 / (1 - r)).re := by
  have hn : 1 - r ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    rw [← this] at hr
    simp at hr
  have hpos := Complex.normSq_pos.mpr hn
  have hs : Complex.normSq r < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg r]
  rw [Complex.div_re]
  simp only [Complex.one_re, one_mul, Complex.one_im, zero_mul, zero_div, add_zero,
    Complex.sub_re]
  rw [← mul_div_assoc, lt_div_iff₀ hpos]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_sub] at *
  nlinarith

private def linearFactors (s : Multiset ℂ) : ℂ[X] :=
  (s.map (fun r : ℂ => X - C r)).prod

private theorem factor_bound (s : Multiset ℂ) (hs : ∀ r ∈ s, ‖r‖ < 1) :
    let F := linearFactors s
    F.eval 1 ≠ 0 ∧
    (s.card : ℝ) ≤ 2 * (F.derivative.eval 1 / F.eval 1).re ∧
    (s ≠ 0 → (s.card : ℝ) < 2 * (F.derivative.eval 1 / F.eval 1).re) := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty => simp [linearFactors]
  | cons r s ih =>
    have hr := hs r (Multiset.mem_cons_self ..)
    have hne : 1-r ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he] at hr
      simp at hr
    obtain ⟨hf,hle,_⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have step : linearFactors (r ::ₘ s) = (X-C r)*linearFactors s := by
      simp [linearFactors]
    have hlog :
        ((linearFactors (r ::ₘ s)).derivative.eval 1 /
          (linearFactors (r ::ₘ s)).eval 1) =
        (1 / (1-r)) + (linearFactors s).derivative.eval 1 / (linearFactors s).eval 1 := by
      rw [step, derivative_mul]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      field_simp [hne,hf] <;> ring
    refine ⟨?_, ?_⟩
    · rw [step, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero hne hf
    · rw [hlog, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have h := pole_contribution hr
      exact ⟨by linarith, fun _ => by linarith⟩

/-- At one, each open-unit-disk root contributes more than one half to
the real part of the logarithmic derivative. Multiplicities are included. -/
theorem schur_degree_lt_log_derivative {P : ℂ[X]} (hm : P.Monic)
    (hs : SchurStable P) (hd : 0 < P.natDegree) :
    (P.natDegree : ℝ) < 2 * (P.derivative.eval 1 / P.eval 1).re := by
  have hcard := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have he : P = linearFactors P.roots :=
    eq_prod_roots_of_monic_of_splits_id hm (IsAlgClosed.splits P)
  have hb := factor_bound P.roots (fun r hr => hs r ((mem_roots hm.ne_zero).mp hr))
  rw [← he, hcard] at hb
  apply hb.2.2
  intro h
  simp [h] at hcard
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Open a scalar measurement return and insert a register of length ν+1.
If the opened dynamics have a pole at one, any stabilizing delay has the
displayed finite bound, determined entirely by the fixed open realization. -/
theorem delayed_return_bound (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ)
    (hA : A.charpoly.eval 1 = 0) (ν : ℕ)
    (hs : SchurStable (retainedClosure A B C D ν).charpoly) :
    let N := phaseNumerator A B C D
    N.eval 1 ≠ 0 ∧ (Fintype.card ι + (ν:ℝ) + 1) <
      2 * ((N.derivative.eval 1 - A.charpoly.derivative.eval 1) / N.eval 1).re := by
  dsimp only
  let L := retainedClosure A B C D ν
  let P := A.charpoly
  let N := phaseNumerator A B C D
  have hdeg : L.charpoly.natDegree = Fintype.card ι + (ν+1) := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  have he : L.charpoly = X^(ν+1)*P-N := retainedClosure_charpoly A B C D ν
  have hv : L.charpoly.eval 1 = -N.eval 1 := by
    simp [he, P, hA]
  have hv' : L.charpoly.derivative.eval 1 = P.derivative.eval 1 - N.derivative.eval 1 := by
    rw [he, derivative_sub,derivative_mul]
    simp [P,hA]
  constructor
  · intro hn
    change N.eval 1 = 0 at hn
    rw [hn, neg_zero] at hv
    have ho := hs 1 hv
    simp at ho
  · have hb := schur_degree_lt_log_derivative L.charpoly_monic hs (by rw [hdeg]; omega)
    rw [hdeg,hv,hv'] at hb
    push_cast at hb
    rw [div_neg, ← neg_div, neg_sub] at hb
    simpa only [add_assoc] using hb

/-- For a fixed finite-dimensional opened matrix and scalar feedback path,
all sufficiently long whole-frame delays prevent internal stability. -/
theorem eventual_failure (A : Matrix ι ι ℂ) (B : Matrix ι Unit ℂ)
    (C : Matrix Unit ι ℂ) (D : Matrix Unit Unit ℂ) (hA : A.charpoly.eval 1 = 0) :
    ∃ k : ℕ, ∀ ν ≥ k, ¬ SchurStable (retainedClosure A B C D ν).charpoly := by
  let N := phaseNumerator A B C D
  let bound := 2 * ((N.derivative.eval 1 - A.charpoly.derivative.eval 1) / N.eval 1).re
  obtain ⟨k,hk⟩ := exists_nat_gt bound
  refine ⟨k,fun ν hν hs => ?_⟩
  have hu := (delayed_return_bound A B C D hA ν hs).2
  change _ < bound at hu
  have hv : (k : ℝ) ≤ ν := by exact_mod_cast hν
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

/-- On opening the only plant measurement, the sampled physical chain is
driven by the controller but cannot drive it. The off-diagonal coupling
and all of the unknown-delay-independent controller matrices are arbitrary. -/
theorem chain_controller_eventual_failure {n : ℕ} (hn : 0 < n) (H : ℂ)
    (controller : Matrix ι ι ℂ) (coupling : Matrix (Fin n) ι ℂ)
    (B : Matrix (Fin n ⊕ ι) Unit ℂ) (C : Matrix Unit (Fin n ⊕ ι) ℂ)
    (D : Matrix Unit Unit ℂ) :
    let A := Matrix.fromBlocks (Joint.Chain.shiftMatrix n H) coupling 0 controller
    ∃ k : ℕ, ∀ ν ≥ k, ¬ SchurStable (retainedClosure A B C D ν).charpoly := by
  apply eventual_failure
  rw [Matrix.charpoly_fromBlocks_zero₂₁, Joint.Chain.shiftMatrix_charpoly]
  simp [Nat.ne_of_gt hn]

/-! Indistinguishability for the separate, input-driven observer problem.
Even a nonlinear estimator that is given the entire unlabelled measurement
record and the entire command cannot recover the current output of every
trajectory for every unknown delay. For the first integrator use a constant
command, and for higher integrators use free ramps. -/

def rampState (n : ℕ) (x : ℂ) : ℂ[X] := if n = 1 then Polynomial.C x else X + Polynomial.C x

def rampCommand (n : ℕ) (k : ℂ) : ℂ := if n = 1 then k⁻¹ else 0

/-- This is an admissible physical state (the Taylor polynomial has degree
strictly below the chain order). -/
theorem ramp_degree {n : ℕ} (hn : 0 < n) (x : ℂ) : (rampState n x).natDegree < n := by
  by_cases ho : n = 1
  · simp [rampState, ho]
  · have hg : (X + Polynomial.C x : ℂ[X]).natDegree ≤ 1 :=
       natDegree_add_le_of_degree_le (by simp) (by simp)
    simp only [rampState, if_neg ho]
    omega

/-- Every sample of the actual continuously held plant on this trajectory
is the indicated affine output, including samples in the prescribed past. -/
theorem ramp_physical_output (n : ℕ) {k : ℂ} (hk : k ≠ 0) (x t : ℂ) :
    Joint.Chain.phaseOutput n k (rampCommand n k) t (rampState n x) = t + x := by
  by_cases ho : n = 1 <;> simp [Joint.Chain.phaseOutput,rampCommand,rampState,ho,hk,add_comm]

/-- The state after a held interval is precisely the state belonging to the
next point on the same ramp. -/
theorem ramp_physical_step (n : ℕ) {k : ℂ} (hk : k ≠ 0) (x t : ℂ) :
    Joint.Chain.held n k (rampCommand n k) t (rampState n x) = rampState n (t+x) := by
  by_cases ho : n = 1 <;> simp [Joint.Chain.held,Joint.Chain.freeShift,rampCommand,rampState,
    ho,hk,add_comm,add_assoc,add_left_comm]

open Filter
open scoped Topology

/-- Two admissible delays, one and two, produce the same entire record for
the same input and have current outputs a unit apart. This impossibility
is for state estimation for every known applied input and every initial
state/history, and permits arbitrary deterministic estimators. -/
theorem unlabelled_delay_no_universal_observer {n : ℕ} (hn : 0 < n)
    {k : ℂ} (hk : k ≠ 0)
    (estimate : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℂ) :
    ¬ ∀ d ∈ ({1,2} : Finset ℕ),
      let x := rampState n (d : ℂ)
      let u := rampCommand n k
      let record := fun t : ℕ => Joint.Chain.phaseOutput n k u ((t:ℂ)-d) x
      (rampState n (d:ℂ)).natDegree < n →
      Tendsto (fun t : ℕ => estimate (fun _ => u) record t -
        Joint.Chain.phaseOutput n k u (t:ℂ) x) atTop (𝓝 0) := by
  intro hall
  have hh (d : ℕ) (hd : d ∈ ({1,2}:Finset ℕ)) :
      Tendsto (fun t : ℕ => estimate (fun _ => rampCommand n k) (fun j => (j:ℂ)) t -
        (t + (d : ℂ))) atTop (𝓝 0) := by
    simpa only [ramp_physical_output _ hk, sub_add_cancel] using hall d hd (ramp_degree hn _)
  have both := (hh 1 (by simp)).sub (hh 2 (by simp))
  have hone : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 0) := by
    convert both using 1
    · ext t
      simp only [Pi.sub_apply, Nat.cast_one, Nat.cast_ofNat]
      ring
    · simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

end Joint.Sensor
end
end CombinedSource108

/-! Source module Joint.SensorRecovery -/
section CombinedSource109

/-! A delayed sample of a freely evolving chain reads a translated
free-output polynomial. Resetting that translated state, using the same
held commands on the plant and on the prediction, leaves a finite
difference of lower degree. This mechanism only uses delayed output. -/
noncomputable section
namespace Joint.SensorRecovery
open Polynomial Joint.Chain

/-- Held commands in chronological order, in units of one command period. -/
def commandTrain (order : ℕ) (k : ℂ) (commands : List ℂ) (p : ℂ[X]) : ℂ[X] :=
  commands.foldl (fun x u => held order k u 1 x) p

theorem commandTrain_difference (order : ℕ) (k : ℂ) (commands : List ℂ) (p q : ℂ[X]) :
    commandTrain order k commands p - commandTrain order k commands q =
      freeShift (commands.length : ℂ) (p-q) := by
  induction commands generalizing p q with
  | nil => simp [commandTrain, freeShift]
  | cons u us ih =>
    change commandTrain order k us (held order k u 1 p) -
      commandTrain order k us (held order k u 1 q) = _
    rw [ih]
    have he : held order k u 1 p - held order k u 1 q = freeShift 1 (p-q) := by
      simp only [held, freeShift, sub_comp]
      abel
    rw [he, freeShift_comp]
    simp

/-- Residual from steering the delayed estimate to zero in a sweep of duration T. -/
def sweep (T τ : ℂ) (p : ℂ[X]) : ℂ[X] := freeShift T (p - freeShift (-τ) p)

theorem physical_sweep {order : ℕ} (k Q τ : ℂ) (commands : List ℂ) (p : ℂ[X])
    (hreset : commandTrain order k commands (freeShift Q (freeShift (-τ) p)) = 0) :
    commandTrain order k commands (freeShift Q p) =
      sweep ((commands.length : ℂ) + Q) τ p := by
  have he := commandTrain_difference order k commands (freeShift Q p)
    (freeShift Q (freeShift (-τ) p))
  rw [hreset, sub_zero] at he
  rw [he, sweep, ← freeShift_comp]
  simp only [freeShift, sub_comp]

theorem freeShift_degree (t : ℂ) (p : ℂ[X]) : (freeShift t p).degree = p.degree := by
  by_cases h : p = 0
  · simp [freeShift, h]
  · have hh : freeShift t p ≠ 0 := by
      change taylor t p ≠ 0
      intro hz
      exact h (taylor_injective t (hz.trans (map_zero _).symm))
    rw [degree_eq_natDegree hh, degree_eq_natDegree h]
    exact congrArg (fun z : ℕ => (z : WithBot ℕ)) (natDegree_taylor p t)

theorem freeShift_leadingCoeff (t : ℂ) (p : ℂ[X]) :
    (freeShift t p).leadingCoeff = p.leadingCoeff := by
  unfold freeShift
  rw [leadingCoeff_comp (by simp : (X + C t).natDegree ≠ 0)]
  simp

/-- Any nonzero residual loses at least one degree on a successful sweep. -/
theorem sweep_degree_lt (T τ : ℂ) {p : ℂ[X]} (hp : p ≠ 0) :
    (sweep T τ p).degree < p.degree := by
  rw [sweep, freeShift_degree]
  exact degree_sub_lt (freeShift_degree _ _).symm hp (freeShift_leadingCoeff _ _).symm

@[simp] theorem sweep_zero (T τ : ℂ) : sweep T τ 0 = 0 := by simp [sweep, freeShift]

/-- At most n successful sweeps clear the full physical n-integrator state. -/
theorem n_sweeps_zero (n : ℕ) (T τ : ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    (sweep T τ)^[n] p = 0 := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero] at hp
    change p=0
    by_contra he
    have := degree_eq_natDegree he
    rw [this] at hp
    exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hp)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases h : p = 0
    · rw [h, sweep_zero, degree_zero]
      exact WithBot.bot_lt_coe n
    · have hlt := sweep_degree_lt T τ h
      rw [degree_eq_natDegree h] at hlt hp
      have hn : p.natDegree ≤ n := Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hp)
      exact hlt.trans_le (WithBot.coe_le_coe.mpr hn)

theorem held_degree_lt (order : ℕ) (k u t : ℂ) (p : ℂ[X]) (hp : p.degree < order) :
    (held order k u t p).degree < order := by
  have hx : (X^order : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdiff : ((X+C t)^order - X^order : ℂ[X]).degree < order := by
    have H := degree_sub_lt (freeShift_degree t (X^order)) (fun he =>
      hx (by
        have h := freeShift_degree t (X^order)
        rw [he, degree_zero] at h
        exact degree_eq_bot.mp h.symm)) (freeShift_leadingCoeff t (X^order))
    simpa [freeShift, pow_comp, degree_X_pow] using H
  unfold held
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · rwa [freeShift_degree]
  · rw [← smul_eq_C_mul]
    exact lt_of_le_of_lt (degree_smul_le _ _) hdiff

theorem commandTrain_degree_lt (order : ℕ) (k : ℂ) (cmd : List ℂ) (p : ℂ[X])
    (hp : p.degree < order) : (commandTrain order k cmd p).degree < order := by
  induction cmd generalizing p with
  | nil => exact hp
  | cons u us ih => exact ih _ (held_degree_lt order k u 1 p hp)

/-- During the quiet interval the actual transported output is either past data
or the value of the current free-output polynomial at the emission time. -/
def quietRead {n : ℕ} (B : ℕ) (τ : ℝ) (past : ℝ → ℂ) (p : ℂ[X]) (j : Fin n) : ℂ :=
  let t : ℝ := B + j.val - τ
  if 0 ≤ t then p.eval (t : ℂ) else past t

theorem read_after_guard {n B : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B) (j : Fin n) :
    0 ≤ (B : ℝ) + j.val - τ ∧ (B : ℝ) + j.val - τ < B + n := by
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hz : (0 : ℝ) ≤ j.val := by positivity
  constructor <;> linarith

theorem quietRead_shift {n B : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    (past : ℝ → ℂ) (p : ℂ[X]) (j : Fin n) :
    quietRead B τ past p j = (freeShift (-(τ:ℂ)) p).eval ((B:ℂ)+j.val) := by
  rw [quietRead, if_pos (read_after_guard hτ hB j).1]
  simp [freeShift,eval_comp,sub_eq_add_neg]

/-- The block of chronological inputs uses only the n transported samples.
The duration of the quiet interval is the public integer B+n. -/
def programSweep (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (B : ℕ) (τ : ℝ) (past : ℝ → ℂ) (p : ℂ[X]) : ℂ[X] :=
  commandTrain n k (U B (quietRead B τ past p)) (freeShift ((B:ℂ)+n) p)

theorem programSweep_degree (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (B : ℕ) (τ : ℝ) (past : ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    (programSweep n k U B τ past p).degree < n := by
  apply commandTrain_degree_lt
  simpa only [freeShift_degree] using hp

/-- Two finite algebraic specifications of a fixed controller's observation and
steering rule. Neither argument of U contains the plant delay or a local read. -/
structure SteeringRule (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ) : Prop where
  length : ∀ (B : ℕ) (v : Fin n → ℂ), (U B v).length = n
  steer : ∀ (B : ℕ) (p : ℂ[X]), p.degree < n →
    commandTrain n k (U B (fun j => p.eval ((B:ℂ)+j.val))) (freeShift ((B:ℂ)+n) p) = 0

theorem programSweep_eq {n B : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ} (hU : SteeringRule n k U)
    (past : ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    programSweep n k U B τ past p = sweep ((n:ℂ) + ((B:ℂ) + n)) τ p := by
  have he : quietRead B τ past p = fun j : Fin n => (freeShift (-(τ:ℂ)) p).eval ((B:ℂ)+j.val) :=
    funext (quietRead_shift hτ hB past p)
  unfold programSweep
  rw [he]
  have hb : (freeShift (-(τ:ℂ)) p).degree < n := by rwa [freeShift_degree]
  have h := physical_sweep k ((B:ℂ)+n) τ _ p (hU.steer B _ hb)
  simpa only [hU.length] using h

/-- The past before each sweep may be arbitrary. This deliberately includes
the complete trace generated by previous, unsuccessful trials. -/
def runSweeps (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (B : ℕ) (τ : ℝ) (past : ℕ → ℝ → ℂ) (p : ℂ[X]) : ℕ → ℂ[X]
  | 0 => p
  | j+1 => programSweep n k U B τ (past j) (runSweeps n k U B τ past p j)

theorem runSweeps_degree (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (B : ℕ) (τ : ℝ) (past : ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) (j : ℕ) :
    (runSweeps n k U B τ past p j).degree < n := by
  induction j with
  | zero => exact hp
  | succ j ih => exact programSweep_degree _ _ _ _ _ _ _ ih

theorem runSweeps_eq {n B : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ} (hU : SteeringRule n k U)
    (past : ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) (j : ℕ) :
    runSweeps n k U B τ past p j = (sweep ((n:ℂ)+((B:ℂ)+n)) (τ:ℂ))^[j] p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runSweeps, programSweep_eq hτ hB hU _ _ (runSweeps_degree _ _ _ _ _ _ _ hp _),
      ih, Function.iterate_succ_apply']

/-- The true state after n open-loop steering sweeps vanishes for every delay in
the entire interval [0,B], independently of the pre-observation history. -/
theorem qualified_trial_resets {n B : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ} (hU : SteeringRule n k U)
    (past : ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    runSweeps n k U B τ past p n = 0 := by
  rw [runSweeps_eq hτ hB hU past p hp, n_sweeps_zero _ _ _ _ hp]

/-- Stages run with B=0,1,2,... . An additional B-tick coast follows each
stage to discard all output still in the transport channel when τ≤B. -/
def atStage (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (τ : ℝ) (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) : ℕ → ℂ[X]
  | 0 => p
  | B+1 => freeShift B (runSweeps n k U B τ (past B) (atStage n k U τ past p B) n)

theorem atStage_degree (n : ℕ) (k : ℂ) (U : ℕ → (Fin n → ℂ) → List ℂ)
    (τ : ℝ) (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) (B : ℕ) :
    (atStage n k U τ past p B).degree < n := by
  induction B with
  | zero => exact hp
  | succ B ih =>
    rw [atStage, freeShift_degree]
    exact runSweeps_degree _ _ _ _ _ _ _ ih _

/-- The fixed schedule succeeds for all sufficiently late stages, at any fixed
real delay, starting from every physical state and arbitrary prehistory. -/
theorem eventual_stage_reset {n : ℕ} {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ}
    (hU : SteeringRule n k U) {τ : ℝ} (hτ : 0 ≤ τ)
    (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, atStage n k U τ past p (B+1) = 0 := by
  obtain ⟨B₀,h₀⟩ := exists_nat_ge τ
  refine ⟨B₀,fun B hB => ?_⟩
  have h : τ ≤ B := le_trans h₀ (by exact_mod_cast hB)
  rw [atStage, qualified_trial_resets hτ h hU _ _ (atStage_degree _ _ _ _ _ _ hp _)]
  simp [freeShift]

/-- At the end of the final B-time zero-input coast every sample still in a
channel of length τ is generated by the already-zero plant. -/
theorem channel_flush {τ B : ℝ} (hτ : τ ≤ B) (t₀ : ℝ) (y : ℝ → ℂ)
    (hy : ∀ t, t₀ ≤ t → t ≤ t₀+B → y t = 0)
    (age : ℝ) (h0 : 0 ≤ age) (ha : age ≤ τ) : y (t₀+B-age) = 0 := by
  apply hy <;> linarith

/-- Explicit phase-by-phase version of the eventual-stage statement. -/
theorem atStage_zero_of_guard {n B : ℕ} {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ}
    (hU : SteeringRule n k U) {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    atStage n k U τ past p (B+1) = 0 := by
  rw [atStage, qualified_trial_resets hτ hB hU _ _ (atStage_degree _ _ _ _ _ _ hp _)]
  simp [freeShift]

/-- At every sweep of every stage after a qualified stage the true polynomial,
the n observed samples and the whole list of commanded inputs are all zero. -/
theorem later_sweeps_silent {n B : ℕ} {k : ℂ} {U : ℕ → (Fin n → ℂ) → List ℂ}
    (hU : SteeringRule n k U) (hz : ∀ b, U b 0 = List.replicate n 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hB : τ ≤ B)
    (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) (j : ℕ) :
    let b := B+1
    let x := runSweeps n k U b τ (past b) (atStage n k U τ past p b) j
    x = 0 ∧ quietRead (n:=n) b τ (past b j) x = 0 ∧
      U b (quietRead b τ (past b j) x) = List.replicate n 0 := by
  dsimp only
  have hb : τ ≤ ((B+1 : ℕ) : ℝ) := hB.trans (by exact_mod_cast B.le_succ)
  have he := atStage_zero_of_guard hU hτ hB past p hp
  have hs := runSweeps_eq hτ hb hU (past (B+1)) (atStage n k U τ past p (B+1))
    (atStage_degree _ _ _ _ _ _ hp _) j
  rw [he] at hs
  have hi : ∀ j, (sweep ((n:ℂ)+(((B+1 : ℕ):ℂ)+n)) (τ:ℂ))^[j] 0 = 0 := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, sweep_zero]
  rw [hi] at hs
  rw [he, hs]
  have hr : quietRead (n:=n) (B+1) τ (past (B+1) j) 0 = 0 := by
    funext a
    rw [quietRead_shift hτ hb]
    simp [freeShift]
  simp [hr, hz _]

/-- A zero held command from a zero state keeps the entire trajectory at zero,
at every real instant inside the hold as well as at its end. -/
theorem zero_hold_trace (n : ℕ) (k s : ℂ) :
    held n k 0 s 0 = 0 ∧ phaseOutput n k 0 s 0 = 0 := by
  simp [held, freeShift, phaseOutput]

/-- The schedule uses n sweeps of B+n observation ticks and n actuation ticks,
followed by B washout ticks. Clock units are the held command period. -/
def stageDuration (n B : ℕ) : ℕ := n * (B + n + n) + B

def stageStart (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | B+1 => stageStart n B + stageDuration n B

theorem deadline_twice (n B : ℕ) :
    2 * stageStart n (B+1) = (n+1)*B*(B+1) + 4*n^2*(B+1) := by
  induction B with
  | zero => simp [stageStart, stageDuration]; ring
  | succ B ih =>
    rw [stageStart, mul_add, ih, stageDuration]
    ring

end Joint.SensorRecovery
end
end CombinedSource109

/-! Source module Joint.SensorReadReset -/
section CombinedSource110

/-! Reconstruction and command synthesis using only scalar measurements in a quiet
window. A real Vandermonde system realizes each reset by n ordinary held commands.
The moment solve is valid over the reals as well as over the complexification. -/
noncomputable section
namespace Joint.SensorReadReset
open Polynomial Joint.Chain Joint.SensorRecovery
open scoped BigOperators

variable {F : Type*} [Field F] [CharZero F]

def readWindow (n : ℕ) (Q : F) (data : Fin n → F) : F[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin n => (i.val:F)-Q) data

/-- Distinct observation times determine the polynomial at the instant
the actuation begins. The arguments of data are the observed output samples. -/
theorem readWindow_exact {n : ℕ} (Q : F) (p : F[X]) (hp : p.degree < n) :
    readWindow n Q (fun i => p.eval ((i.val:F)-Q)) = p := by
  have hi : Function.Injective (fun i : Fin n => (i.val:F)-Q) := by
    intro i j h
    exact Fin.ext (Nat.cast_inj.mp (sub_left_inj.mp h))
  apply (Lagrange.eq_interpolate hi.injOn ?_).symm
  simpa using hp

/-- The order and gain are fixed. Every weight is a fixed linear combination
of the coefficients of the polynomial to be cancelled. -/
def stepWeights (n : ℕ) (p : F[X]) : Fin (n+1) → F :=
  ((Matrix.vandermonde (fun i : Fin (n+1) => (n:F)-i.val)).transpose)⁻¹.mulVec
    (fun i : Fin (n+1) => p.coeff (n-i.val) / (n.choose (n-i.val) : F))

/-- Translate powers at the n+1 successive switching times and prescribe
all n+1 polynomial coefficients by one nonsingular linear system. -/
theorem weights_realize {n : ℕ} (p : F[X]) (hp : p.natDegree ≤ n) :
    (∑ i, C (stepWeights n p i) * (X + C ((n:F)-i.val))^n) = p := by
  classical
  let v : Fin (n+1) → F := fun i => (n:F)-i.val
  have hv : Function.Injective v := by
    intro i j h
    exact Fin.ext (Nat.cast_inj.mp (sub_right_inj.mp h))
  let M := (Matrix.vandermonde v).transpose
  have hd : M.det ≠ 0 := by
    simpa [M] using Matrix.det_vandermonde_ne_zero_iff.mpr hv
  let b := stepWeights n p
  have hb : M.mulVec b = (fun i : Fin (n+1) => p.coeff (n-i.val) / (n.choose (n-i.val) : F)) := by
    change M.mulVec (M⁻¹.mulVec _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  change (∑ i, C (b i) * (X + C ((n:F)-i.val))^n) = p
  ext j
  simp only [finset_sum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hj : j ≤ n
  · have hc : (n.choose j : F) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    let r : Fin (n+1) := ⟨n-j,by omega⟩
    have hs := congrFun hb r
    change (∑ i : Fin (n+1), (v i)^r.val * b i) = _ at hs
    have hr : n-r.val=j := by dsimp [r]; omega
    rw [hr] at hs
    calc
      _ = (∑ i : Fin (n+1), (v i)^r.val * b i) * (n.choose j:F) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; dsimp [v,r]; ring
      _ = _ := by rw [hs]; exact div_mul_cancel₀ _ hc
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    simp [Nat.choose_eq_zero_of_lt (by omega : n<j)]

def heldLevel (b : ℕ → ℂ) (t : ℕ) : ℂ := ∑ i ∈ Finset.range t, b i

def commandsUpTo (b : ℕ → ℂ) (t : ℕ) : List ℂ :=
  (List.range t).map fun i => heldLevel b (i+1)

theorem train_from_steps (n : ℕ) (k : ℂ) (p : ℂ[X]) (b : ℕ → ℂ) (t : ℕ) :
    commandTrain n k (commandsUpTo b t) p =
      freeShift (t:ℂ) p +
        C k * ((∑ i ∈ Finset.range t, C (b i) * (X+C ((t:ℂ)-i))^n)
            - C (heldLevel b t) * X^n) := by
  induction t with
  | zero => simp [commandTrain,commandsUpTo,heldLevel,freeShift]
  | succ t ih =>
    have hcmd : commandsUpTo b (t+1) = commandsUpTo b t ++ [heldLevel b (t+1)] := by
      simp [commandsUpTo,List.range_succ]
    rw [hcmd]
    change (List.foldl _ p (commandsUpTo b t ++ _)) = _
    rw [List.foldl_append]
    change held n k (heldLevel b (t+1)) 1 (commandTrain n k (commandsUpTo b t) p) = _
    rw [ih, held]
    simp only [freeShift, add_comp, comp_assoc, X_comp, C_comp, mul_comp, sub_comp, pow_comp,
      Polynomial.sum_comp, Nat.cast_succ, Finset.sum_range_succ, heldLevel]
    have hsum : (∑ i ∈ Finset.range t, C (b i) * (X + 1 + C ((t:ℂ)-i))^n) =
        ∑ i ∈ Finset.range t, C (b i) * (X + C ((t:ℂ)+1-i))^n := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (t:ℂ)+1-i=1+((t:ℂ)-i) by ring, map_add, map_one, add_assoc]
    simp only [map_one, add_sub_cancel_left, hsum, map_add, map_mul, map_one]
    rw [show X + 1 + C (t:ℂ) = X + (C (t:ℂ)+1) by ring]
    ring

/-- Values of the cancelling step increments are extended past their prescribed domain by zero. -/
def stepStream (n : ℕ) (r : ℂ[X]) (i : ℕ) : ℂ :=
  if h : i < n+1 then stepWeights n r ⟨i,h⟩ else 0

def cancelTarget (n : ℕ) (k : ℂ) (p : ℂ[X]) : ℂ[X] := C (-(k⁻¹)) * freeShift n p

def resetCommands (n : ℕ) (k : ℂ) (p : ℂ[X]) : List ℂ :=
  commandsUpTo (stepStream n (cancelTarget n k p)) n

theorem resetCommands_length (n : ℕ) (k : ℂ) (p : ℂ[X]) :
    (resetCommands n k p).length = n := by simp [resetCommands,commandsUpTo]

theorem resetCommands_steer {n : ℕ} {k : ℂ} (hk : k ≠ 0) (p : ℂ[X]) (hp : p.degree < n) :
    commandTrain n k (resetCommands n k p) p = 0 := by
  let r := cancelTarget n k p
  let b := stepStream n r
  have hr : r.degree < n := by
    have hg : (freeShift (n:ℂ) p).degree < n := by rwa [freeShift_degree]
    change (C (-(k⁻¹)) * freeShift n p).degree < _
    rw [degree_C_mul (neg_ne_zero.mpr (inv_ne_zero hk))]
    exact hg
  have hw := weights_realize (n:=n) r (natDegree_le_of_degree_le hr.le)
  have he : (∑ i ∈ Finset.range (n+1), C (b i) * (X+C ((n:ℂ)-i))^n) = r := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [b,stepStream,dif_pos (Fin.isLt _)] using hw
  have he0 := congrArg (fun z : ℂ[X] => z.coeff n) he
  simp only [finset_sum_coeff,coeff_C_mul,coeff_X_add_C_pow,Nat.sub_self,pow_zero,
    Nat.choose_self,Nat.cast_one,mul_one,one_mul] at he0
  rw [coeff_eq_zero_of_degree_lt hr,Finset.sum_range_succ] at he0
  rw [Finset.sum_range_succ] at he
  simp only [sub_self,map_zero,add_zero] at he
  have hb : b n = -heldLevel b n := by unfold heldLevel; linear_combination he0
  rw [hb,map_neg,neg_mul,← sub_eq_add_neg] at he
  change commandTrain n k (commandsUpTo b n) p = _
  rw [train_from_steps,he]
  change freeShift _ p + C k * (C (-(k⁻¹)) * freeShift _ p) = 0
  rw [← mul_assoc,← map_mul,mul_neg,mul_inv_cancel₀ hk,map_neg,map_one,neg_one_mul,add_neg_cancel]

/-- The controller estimates the free-output polynomial at the first command
instant from the last n quiet samples, and applies the prescribed commands. -/
def readAndSteer (n : ℕ) (k : ℂ) (_B : ℕ) (data : Fin n → ℂ) : List ℂ :=
  resetCommands n k (readWindow n n data)

theorem readAndSteer_rule {n : ℕ} {k : ℂ} (hk : k ≠ 0) :
    SteeringRule n k (readAndSteer n k) where
  length B data := resetCommands_length _ _ _
  steer B p hp := by
    have hsh : (freeShift ((B:ℂ)+n) p).degree < n := by rwa [freeShift_degree]
    have he := readWindow_exact (n:ℂ) _ hsh
    have hs (i : Fin n) : (freeShift ((B:ℂ)+n) p).eval ((i.val:ℂ)-n) = p.eval ((B:ℂ)+i.val) := by
      simp only [freeShift,eval_comp,eval_add,eval_X,eval_C]; congr 1; ring
    simp_rw [hs] at he
    unfold readAndSteer
    rw [he]
    exact resetCommands_steer hk _ hsh

theorem readAndSteer_zero (n : ℕ) (k : ℂ) (B : ℕ) :
    readAndSteer n k B (fun _ => 0) = List.replicate n 0 := by
  have hw : readWindow n (n:ℂ) (fun _ => 0) = 0 := by
    unfold readWindow
    exact map_zero _
  rw [readAndSteer,hw]
  have hs : ∀ i, stepStream n (cancelTarget n k 0) i = 0 := by
    intro i
    simp [stepStream,cancelTarget,freeShift,stepWeights,Matrix.mulVec, dotProduct]
  simp [resetCommands,commandsUpTo,heldLevel,hs]
  
theorem physical_delay_only_reset {n : ℕ} {k : ℂ} (hk : k ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (past : ℕ → ℕ → ℝ → ℂ) (p : ℂ[X]) (hp : p.degree < n) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, atStage n k (readAndSteer n k) τ past p (B+1) = 0 :=
  eventual_stage_reset (readAndSteer_rule hk) hτ _ _ hp

end Joint.SensorReadReset
end
end CombinedSource110

/-! Source module Joint.SensorReal -/
section CombinedSource111

/-! The delayed-output read/reset program preserves real data.
Its complexified commands agree exactly with a computation over the reals. -/
noncomputable section
namespace Joint.SensorReal
open Polynomial Joint.Chain Joint.SensorReadReset
open scoped BigOperators

theorem readWindow_ofReal (n : ℕ) (Q : ℝ) (data : Fin n → ℝ) :
    (readWindow n Q data).map (algebraMap ℝ ℂ) =
      readWindow n (Q:ℂ) (fun i => (data i : ℂ)) := by
  classical
  simp [readWindow,Lagrange.interpolate_apply,Lagrange.basis,Lagrange.basisDivisor,
    Polynomial.map_sum,Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub]

private theorem matrix_inv_ofReal {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℝ) :
    (M.map (algebraMap ℝ ℂ))⁻¹ = M⁻¹.map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, map_mul, map_inv₀, RingHom.map_det, RingHom.map_adjugate]
  congr 1
  exact congrArg (fun A : Matrix N N ℂ => A i j) ((algebraMap ℝ ℂ).map_adjugate M).symm

theorem stepWeights_ofReal (n : ℕ) (p : ℝ[X]) (i : Fin (n+1)) :
    stepWeights n (p.map (algebraMap ℝ ℂ)) i = ((stepWeights n p i : ℝ) : ℂ) := by
  let M := (Matrix.vandermonde (fun i : Fin (n+1) => (n:ℝ)-i.val)).transpose
  have he : (Matrix.vandermonde (fun i : Fin (n+1) => (n:ℂ)-i.val)).transpose =
      M.map (algebraMap ℝ ℂ) := by
    ext a b
    simp [M,Matrix.vandermonde_apply]
  unfold stepWeights
  rw [he,matrix_inv_ofReal]
  simp [M,Matrix.mulVec,dotProduct,Complex.ofReal_sum]

/-- A real-valued version of the held command program. -/
def realCommands (n : ℕ) (k : ℝ) (data : Fin n → ℝ) : List ℝ :=
  let p := readWindow n (n:ℝ) data
  let target := C (-k⁻¹) * p.comp (X + C (n:ℝ))
  let b := fun i : ℕ => if h : i<n+1 then stepWeights n target ⟨i,h⟩ else 0
  (List.range n).map fun i => ∑ j ∈ Finset.range (i+1), b j

/-- At every order and gain the preprint's program uses only real held inputs
for real transported measurements. -/
theorem readAndSteer_ofReal (n : ℕ) (k : ℝ) (B : ℕ) (data : Fin n → ℝ) :
    readAndSteer n (k:ℂ) B (fun i => (data i : ℂ)) =
      (realCommands n k data).map Complex.ofReal := by
  let target : ℝ[X] := C (-k⁻¹) * (readWindow n (n:ℝ) data).comp (X + C (n:ℝ))
  have ht : cancelTarget n (k:ℂ) (readWindow n (n:ℂ) (fun i => (data i : ℂ))) =
      target.map (algebraMap ℝ ℂ) := by
    simp [target,cancelTarget,freeShift,Polynomial.map_comp,Polynomial.map_mul,readWindow_ofReal]
  unfold readAndSteer resetCommands commandsUpTo realCommands
  simp only [ht,List.map_map]
  apply List.map_congr_left
  intro i hi
  change _ = ((∑ j ∈ Finset.range (i+1), if h : j < n+1 then stepWeights n target ⟨j,h⟩ else 0 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j<n+1
  · simp only [stepStream,dif_pos h,stepWeights_ofReal]
  · simp [stepStream,h]

end Joint.SensorReal
end
end CombinedSource111

/-! Source module Joint.SignalFeedback -/
section CombinedSource112
/-! Construction of the causal square-summable solution to the delayed feedback
equation from a boundary gain bound. The energy of the disturbance is unrestricted. -/
noncomputable section
namespace Joint.SignalEnergy
open AddCircle Filter
abbrev Signal := ℓ²(ℤ, ℂ)
def causalSpace : Submodule ℂ Signal where
  carrier := {x | ∀ k : ℤ, k<0 → x k=0}
  zero_mem' := by intro k _; rfl
  add_mem' := by intro x y hx hy k hk; change x k+y k=0; rw [hx k hk,hy k hk,add_zero]
  smul_mem' := by intro a x hx k hk; change a*x k=0; rw [hx k hk,mul_zero]
instance causalComplete : CompleteSpace causalSpace := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  change IsClosed {x : Signal | ∀ k : ℤ, k<0 → x k=0}
  rw [show {x : Signal | ∀ k : ℤ, k<0 → x k=0} =
      ⋂ (k : ℤ) (_ : k<0), {x : Signal | x k=0} by ext; simp]
  exact isClosed_iInter (fun k => isClosed_iInter (fun _ => isClosed_eq
    ((continuous_apply k).comp lp.uniformContinuous_coe.continuous) continuous_const))
/-- A causal operator determined by a summable physical impulse sequence. -/
def channel (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) {M : ℝ}
    (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x : causalSpace) : causalSpace :=
  ⟨_,(causal_convolution_l2_bound h hh hM x.val x.property).choose_spec.1⟩
theorem channel_apply (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) {M : ℝ}
    (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x : causalSpace) (k : ℕ) :
    (channel h hh hM x).val k = ∑ j ∈ Finset.range (k+1), h j * x.val ((k:ℤ)-j) :=
  (causal_convolution_l2_bound h hh hM x.val x.property).choose_spec.2.1 k
theorem channel_norm (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) {M : ℝ}
    (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x : causalSpace) :
    ‖channel h hh hM x‖ ≤ M*‖x‖ :=
  (causal_convolution_l2_bound h hh hM x.val x.property).choose_spec.2.2
theorem channel_sub (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) {M : ℝ}
    (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ M) (x y : causalSpace) :
    channel h hh hM (x-y)=channel h hh hM x-channel h hh hM y := by
  apply Subtype.ext; apply lp.ext; funext k
  by_cases hk : k<0
  · exact ((channel h hh hM (x-y)).property k hk).trans
      (((channel h hh hM x-channel h hh hM y : causalSpace).property k hk).symm)
  · obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hk)
    change (channel h hh hM (x-y)).val a = (channel h hh hM x).val a-(channel h hh hM y).val a
    simp only [channel_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply mul_sub
theorem closed_disturbance (h : ℕ → ℂ) (hh : Summable (fun j => ‖h j‖)) {μ : ℝ}
    (hμ : 0≤μ) (hc : μ<1) (hM : ∀ t : TimeCircle, ‖response h t‖ ≤ μ)
    (e : causalSpace) :
    ∃! v : causalSpace, v=channel h hh hM v+e ∧ ‖v‖≤‖e‖/(1-μ) := by
  let f (v : causalSpace) := channel h hh hM v+e
  have hf : ContractingWith (⟨μ,hμ⟩ : NNReal) f := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (channel h hh hM x+e) (channel h hh hM y+e) ≤ μ*dist x y
    rw [dist_eq_norm,show channel h hh hM x+e-(channel h hh hM y+e)=channel h hh hM x-channel h hh hM y by abel,
      ← channel_sub,dist_eq_norm]
    exact channel_norm h hh hM (x-y)
  let v := hf.fixedPoint f
  have he : v=channel h hh hM v+e := hf.fixedPoint_isFixedPt.eq.symm
  have hv := Joint.Consequences.disturbance_bounds (z:=channel h hh hM v) (u:=channel h hh hM v)
    hμ hc hμ he (channel_norm h hh hM v) (channel_norm h hh hM v) (channel_norm h hh hM v)
  exact ⟨v, ⟨he,hv.1⟩, fun w hw => hf.fixedPoint_unique hw.1.symm⟩
/-- Each prefix zero represents one full frame of transport. -/
def prependZero (h : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j+1 => h j
def lag (ν : ℕ) (h : ℕ → ℂ) : ℕ → ℂ := prependZero^[ν] h
theorem lag_summable {h : ℕ → ℂ} (hh : Summable (fun j => ‖h j‖)) (ν : ℕ) :
    Summable (fun j => ‖lag ν h j‖) := by
  induction ν with
  | zero => exact hh
  | succ ν ih =>
    rw [lag,Function.iterate_succ_apply']
    exact (summable_nat_add_iff 1).mp ih
theorem lag_norm {h : ℕ → ℂ} (hh : Summable (fun j => ‖h j‖)) (ν : ℕ) (t : TimeCircle) :
    ‖response (lag ν h) t‖=‖response h t‖ := by
  induction ν with
  | zero => rfl
  | succ ν ih =>
    rw [← ih, response_apply _ (lag_summable hh (ν+1)), response_apply _ (lag_summable hh ν)]
    have hs : Summable (fun j : ℕ => lag (ν+1) h j*fourier (j:ℤ) t) := by
      apply Summable.of_norm
      simpa only [norm_mul, show ∀ k : ℤ, ‖fourier k t‖=1 from fun _ => Circle.norm_coe _, mul_one]
        using lag_summable hh (ν+1)
    rw [hs.tsum_eq_zero_add]
    rw [show lag (ν+1) h=prependZero (lag ν h) by exact Function.iterate_succ_apply' ..]
    simp only [prependZero,Nat.cast_succ,fourier_add,zero_mul,zero_add]
    conv_lhs => arg 1; arg 1; ext j; rw [← mul_assoc]
    rw [tsum_mul_right,norm_mul,show ‖fourier 1 t‖=1 from Circle.norm_coe _,mul_one]
theorem delayed_disturbance_bounds (h g u : ℕ → ℂ)
    (hh : Summable (fun j => ‖h j‖)) (hg : Summable (fun j => ‖g j‖))
    (hu : Summable (fun j => ‖u j‖)) {μ G : ℝ} (hμ : 0≤μ) (hc : μ<1) (hG : 0≤G)
    (hb : ∀ t : TimeCircle, ‖response h t‖ ≤ μ) (gb : ∀ t : TimeCircle, ‖response g t‖ ≤ μ)
    (ub : ∀ t : TimeCircle, ‖response u t‖ ≤ G) (ν : ℕ) (e : causalSpace) :
    ∃ v : causalSpace,
      (∀ k : ℕ, v.val k=(∑ j ∈ Finset.range (k+1), lag ν h j*v.val ((k:ℤ)-j))+e.val k) ∧
      ‖v‖≤‖e‖/(1-μ) ∧ ‖channel g hg gb v‖≤μ/(1-μ)*‖e‖ ∧
      ‖channel u hu ub v‖≤G/(1-μ)*‖e‖ := by
  have lb (t : TimeCircle) : ‖response (lag ν h) t‖ ≤ μ := (lag_norm hh ν t).trans_le (hb t)
  obtain ⟨v, ⟨hv, _⟩, _⟩ := closed_disturbance _ (lag_summable hh ν) hμ hc lb e
  refine ⟨v, fun k => ?_, Joint.Consequences.disturbance_bounds hμ hc hG hv
    (channel_norm _ _ _ v) (channel_norm _ _ _ v) (channel_norm _ _ _ v)⟩
  have he := congrArg (fun w : causalSpace => w.val (k:ℤ)) hv
  change v.val k=(channel _ _ lb v).val k+e.val k at he
  rwa [channel_apply] at he
end Joint.SignalEnergy
end
end CombinedSource112

/-! Source module Joint.TransportLinear -/
section CombinedSource113

/-! Identification of the chronological controller-memory update with the
retained linear realization used in the characteristic-polynomial proof. -/
namespace Joint.Transport
open Matrix Article15
noncomputable section
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def linearAdvance (A : Matrix σ σ ℂ) (B : Matrix σ Unit ℂ) (x : σ → ℂ) (y : ℂ) :=
  A *ᵥ x + B *ᵥ (fun _ => y)

def linearOutput (C : ℝ → Matrix Unit σ ℂ) (D : ℝ → Matrix Unit Unit ℂ)
    (x : σ → ℂ) (y : ℂ) (θ : ℝ) : ℂ := (C θ *ᵥ x) () + D θ () () * y

private lemma read_last (ν : ℕ) (η : Fin (ν+1) → ℂ) :
    delayOutput ν *ᵥ η = fun _ => η (Fin.last ν) := by
  ext i
  simp [delayOutput, Matrix.mulVec, Matrix.replicateRow, single_dotProduct]

private lemma input_value (ν : ℕ) (v : Unit → ℂ) (i : Fin (ν+1)) :
    (delayInput ν *ᵥ v) i = if i = 0 then v () else 0 := by
  simp [delayInput, Matrix.mulVec, Matrix.replicateCol, dotProduct, Pi.single_apply, eq_comm]

theorem retained_update (A : Matrix σ σ ℂ) (B : Matrix σ Unit ℂ)
    (C : ℝ → Matrix Unit σ ℂ) (D : ℝ → Matrix Unit Unit ℂ) (ν : ℕ) (θ : ℝ)
    (s : (σ → ℂ) × (Fin (ν+1) → ℂ)) :
    retainedClosure A B (C θ) (D θ) ν *ᵥ Sum.elim s.1 s.2 =
      let s' := storedLoop ν θ (linearAdvance A B) (linearOutput C D) s
      Sum.elim s'.1 s'.2 := by
  rw [retainedClosure, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, read_last]
  ext i
  cases i with
  | inl i => rfl
  | inr i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Sum.elim_inr, Pi.add_apply, ← Matrix.mulVec_mulVec, input_value, delayShift_mulVec_zero, if_pos rfl, zero_add, storedLoop, Fin.cons_zero, linearOutput]
      congr 1
      simp [Matrix.mulVec, dotProduct]
    | succ i =>
      simp [storedLoop, ← Matrix.mulVec_mulVec, input_value, delayShift_mulVec_succ]

theorem retained_trajectory (A : Matrix σ σ ℂ) (B : Matrix σ Unit ℂ)
    (C : ℝ → Matrix Unit σ ℂ) (D : ℝ → Matrix Unit Unit ℂ) (H τ : ℝ)
    (ν : ℕ) (physical : σ → ℂ) (past : ℝ → ℂ) (k : ℕ) :
    let θ := phase H τ
    (retainedClosure A B (C θ) (D θ) ν)^k *ᵥ
      Sum.elim physical (packet past H θ (ν+1) 0) =
      let s := loopFrames (ν:=ν) H τ (linearAdvance A B) (linearOutput C D) physical past k
      Sum.elim s.1 s.2 := by
  dsimp only
  induction k with
  | zero => simp [loopFrames]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, retained_update]
    simp [loopFrames, Function.iterate_succ_apply']
end
end Joint.Transport
end CombinedSource113

/-! Source module Joint.TransportUnforced -/
section CombinedSource114

namespace Joint.Frame
open Matrix Polynomial
noncomputable section

private theorem free_basis {n : ℕ} (j : Fin n) : free (Pi.single j (1:ℂ)) = X^j.val := by
  have hp : (X^j.val : ℂ[X]) ∈ degreeLT ℂ n := mem_degreeLT.mpr (by simpa using j.isLt)
  calc free (Pi.single j (1:ℂ)) = free (fun i : Fin n => (X^j.val : ℂ[X]).coeff i) := by
         apply congrArg free
         funext i
         simp [Pi.single_apply,coeff_X_pow,Fin.ext_iff,eq_comm]
       _ = _ := free_recovers hp

/-- With local injection omitted the error matrix after m ticks is exactly the
matrix of translating the free polynomial by mh. -/
theorem unforced_matrix_power {n : ℕ} (hn : 0 < n) (m : ℕ) (h : ℂ) :
    (observerErrorMatrix h (0 : Fin n → ℂ))^m = Joint.Chain.shiftMatrix n ((m:ℂ)*h) := by
  ext i j
  let e := (Pi.single j (1:ℂ) : Fin n → ℂ)
  have he := observerErrorMatrix_physical hn m 0 0 h (0 : Fin n → ℂ) e e
  simp only [free_zero,Joint.Chain.mismatch_unforced_frame] at he
  simp only [Joint.Chain.mismatch, sub_self, sub_zero] at he
  have hc := congrArg (fun p : ℂ[X] => p.coeff i.val) he.symm
  dsimp only at hc
  rw [free_coeff] at hc
  dsimp only [e] at hc
  rw [Matrix.mulVec_single_one, Matrix.col_apply, free_basis] at hc
  simpa only [Joint.Chain.shiftMatrix, Joint.Chain.freeShift, pow_comp, X_comp] using hc

theorem unforced_matrix_charpoly {n : ℕ} (hn : 0 < n) (m : ℕ) (h : ℂ) :
    ((observerErrorMatrix h (0 : Fin n → ℂ))^m).charpoly = (X-1)^n := by
  rw [unforced_matrix_power hn, Joint.Chain.shiftMatrix_charpoly]

end
end Joint.Frame
end CombinedSource114

/-! Source module Joint.TransportUnits -/
section CombinedSource115
/-! Physical-time Taylor coordinates and normalized-frame coordinates are linearly
related by substituting H X into the free-output polynomial. The conjugacy
commutes with actual held evolution at every real instant, including the fast
observer injection, and induces time-dependent output and coordinate formulas. -/
namespace Joint.Frame
open Polynomial
noncomputable section

def rescale (H : ℂ) (p : ℂ[X]) : ℂ[X] := p.comp (C H * X)

theorem rescale_inverse {H : ℂ} (hH : H ≠ 0) (p : ℂ[X]) : rescale H⁻¹ (rescale H p) = p := by
  simp only [rescale, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hH, map_one, one_mul, comp_X]

theorem rescale_coeff (H : ℂ) (p : ℂ[X]) (i : ℕ) :
    (rescale H p).coeff i = p.coeff i * H^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change ((p+q).comp _).coeff i = _
    unfold rescale at hp hq
    rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial j a =>
    simp only [rescale, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    split_ifs with hij
    · subst j; ring
    · ring

theorem rescale_held (n : ℕ) (H K u φ : ℂ) (p : ℂ[X]) :
    rescale H (Joint.Chain.held n (K/n.factorial) u (H*φ) p) =
      Joint.Chain.held n (K*H^n/n.factorial) u φ (rescale H p) := by
  have unit : (C H : ℂ[X])*X + C (H*φ) = C H * (X+C φ) := by rw [mul_add,map_mul]
  simp only [rescale, Joint.Chain.held, Joint.Chain.freeShift, add_comp, comp_assoc, mul_comp,
    C_comp, sub_comp, pow_comp, X_comp, unit, mul_pow, ← map_pow]
  simp only [div_eq_mul_inv, map_mul]
  ring

theorem rescale_phaseOutput (n : ℕ) (H K u φ : ℂ) (p : ℂ[X]) :
    Joint.Chain.phaseOutput n (K/n.factorial) u (H*φ) p =
      Joint.Chain.phaseOutput n (K*H^n/n.factorial) u φ (rescale H p) := by
  simp [Joint.Chain.phaseOutput, rescale, eval_comp, mul_pow]; ring

theorem rescale_observer (n : ℕ) (H K u φ : ℂ) (L p q : ℂ[X]) :
    Prod.map (rescale H) (rescale H) (Joint.Chain.observerTick n (K/n.factorial) u (H*φ) L (p,q)) =
      Joint.Chain.observerTick n (K*H^n/n.factorial) u φ (rescale H L) (rescale H p, rescale H q) := by
  apply Prod.ext
  · exact rescale_held .. 
  · change rescale H (Joint.Chain.held n _ u _ q + C (p.eval 0-q.eval 0)*L) = _
    have ha (a b : ℂ[X]) : rescale H (a+b) = rescale H a + rescale H b := add_comp
    rw [ha,rescale_held]
    simp [Joint.Chain.observerTick, rescale, mul_comp, eval_comp]

/-- The order-i physical Taylor coordinate at the actual time φH is precisely
H^{-i} times the coordinate used in the intersample real-time theorem. -/
theorem physical_jet_identity {H : ℂ} (hH : H ≠ 0) (n i : ℕ) (K u φ : ℂ) (p : ℂ[X]) :
    (Joint.Chain.held n (K/n.factorial) u (H*φ) p).coeff i =
      (Joint.Chain.held n (K*H^n/n.factorial) u φ (rescale H p)).coeff i / H^i := by
  rw [← rescale_held, rescale_coeff, mul_div_cancel_right₀ _ (pow_ne_zero _ hH)]

/-- Physical Taylor coordinates, in seconds, obtained by transforming the full
frame state at the start of the hold back to the original time variable. -/
def physicalJet {n ν : ℕ} (H K β : ℝ) (x : State n ν) (φ : ℝ) (i : Fin n) : ℂ :=
  let γ := K*H^n
  (Joint.Chain.held n ((K:ℂ)/n.factorial) (command β γ x) ((H:ℂ)*φ)
    (rescale (H:ℂ)⁻¹ (free (plant x)))).coeff i

theorem physicalJet_eq {n ν : ℕ} {H : ℝ} (hH : 0 < H) (K β : ℝ) (x : State n ν)
    (φ : ℝ) (i : Fin n) :
    physicalJet H K β x φ i = jet (β:ℂ) ((K*H^n:ℝ):ℂ) x φ i / (H:ℂ)^i.val := by
  have hc : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [physicalJet, physical_jet_identity hc]
  have hback : rescale (H:ℂ) (rescale (H:ℂ)⁻¹ (free (plant x))) = free (plant x) := by
    simpa using rescale_inverse (inv_ne_zero hc) (free (plant x))
  rw [hback]
  simp [jet]

private theorem div_rearrange (M R b A : ℝ) : M*R*b/A = (M/A)*R*b := by ring

theorem paper_physical_jet_decay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {h K kI τ : ℝ} (hh : 0 < h) (hI : 0 < kI) (hτ : 0 ≤ τ)
    (hg : (2:ℝ)^(n+1) < K*kI*(period m h)^(n+1))
    (L : Fin n → ℂ) (hE : Article15.SchurStable (paperObserver m h L).charpoly) :
    let H := period m h
    let E := paperObserver m h L
    let β := paperBeta m h kI
    let γ := paperGamma n m h K
    let θ := Transport.phase H τ
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (physical : Core n → ℂ) (past : ℝ → ℂ) (B : ℝ),
      (∀ s, -τ ≤ s → s < 0 → ‖past s‖ ≤ B) → ∀ (k : ℕ) (φ : ℝ), 0 ≤ φ → φ ≤ 1 →
      ∀ i : Fin n, ‖physicalJet H K β (trajectory E m β γ θ
        (Transport.startState physical past H τ) k) φ i‖ ≤
        (M / H^i.val) * Real.exp (-a * (((k : ℝ)+φ)*H)) * max ‖physical‖ B := by
  dsimp only
  have hH : 0 < period m h := mul_pos (by exact_mod_cast hm) hh
  have hb : 0 < paperBeta m h kI := mul_pos hI hH
  have hs : (2:ℝ)^(n+1) < paperBeta m h kI * paperGamma n m h K := by rwa [physical_gain_identity]
  apply Exists.elim (intersample_time_decay hn hm _ hE hb hs hH hτ)
  intro M rest
  rcases rest with ⟨a,hM,ha,hwithin⟩
  refine ⟨M,a,hM,ha,?_⟩
  intro physical past B hist k φ h0 h1 i
  have hbound := hwithin physical past B hist k ⟨0,hm⟩ φ h0 h1 (Sum.inl i)
  rw [physicalJet_eq hH, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  exact (div_le_div_of_nonneg_right hbound (pow_pos hH i.val).le).trans_eq (div_rearrange ..)
end
end Joint.Frame
end CombinedSource115
