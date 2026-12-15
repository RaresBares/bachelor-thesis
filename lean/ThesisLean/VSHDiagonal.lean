/-
Lemma (Vector Spherical Harmonics on the Diagonal), proofs/20_SincKernel.tex,
label `cor:SincKernelDiagonal`.

Let `ℓ ∈ ℕ` (so `ℓ ≥ 1`).  Then, for every `r̂ ∈ S²`,
  `∑_{m=-ℓ}^{ℓ} |Φ_{ℓm}(r̂)|² = ∑_{m=-ℓ}^{ℓ} |Ψ_{ℓm}(r̂)|² = (2ℓ+1)/(4π)`   (`eq:SincKernelDiagonal`)
with the normalized vector spherical harmonics `Φ_{ℓm}` and `Ψ_{ℓm}` (`def:vsh`).

Modelling.
* Spherical coordinates (`def:spherical_coords`, `eq:spherical_coords`, `eq:spherical_basis`):
  the point with polar angle `θ` and azimuth `φ` is `sphericalPoint θ φ` of
  `ThesisLean.SphereSampling`, an element of `EuclideanSpace ℝ (Fin 3)`; `S²` is the unit sphere
  `Metric.sphere 0 1`.  The vectors `θ̂` and `φ̂` are `thetaHat θ φ` and `phiHat φ`, as elements of
  `ℂ³ = EuclideanSpace ℂ (Fin 3)` with real entries.
* The spherical harmonics `Y_ℓ^m`, `m ∈ {-ℓ, …, ℓ}`, of the fixed degree `ℓ` are arbitrary
  functions `Y : ℤ → ℝ → ℝ → ℂ` of the coordinates `(θ, φ)`; they are not constructed from the
  associated Legendre functions.  The Legendre polynomial `P_ℓ` is an arbitrary function
  `P : ℝ → ℝ`.
* The partial derivatives are `dθ u θ φ = ∂u/∂θ` and `dφ u θ φ = ∂u/∂φ` (one-variable `deriv`).
  The surface gradient is the formula `eq:surface_gradient`,
    `∇_Ω u = θ̂ ∂u/∂θ + φ̂ (1/sin θ) ∂u/∂φ`         (`surfaceGradient`),
  and the Laplace–Beltrami operator is the formula `eq:LaplaceBeltrami`,
    `Δ_Ω u = (1/sin θ) ∂/∂θ (sin θ ∂u/∂θ) + (1/sin² θ) ∂²u/∂φ²`   (`laplaceBeltrami`).
  Both formulas are used for polar angles `θ ∈ (0, π)`, where `sin θ ≠ 0`.
* The cross product `r̂ × v` of the real vector `r̂` with `v ∈ ℂ³` is Mathlib's `crossProduct`
  of the complexified `r̂` with `v` (`cross`).
* The normalized vector spherical harmonics are functions
  `Φ Ψ : ℤ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)` (only their values on `S²`
  matter).  At every point with polar angle `θ ∈ (0, π)` they are given by `eq:vsh` and
  `eq:vsh_normalized`,
    `Ψ_{ℓm} = ∇_Ω Y_ℓ^m / √(ℓ(ℓ+1))`,   `Φ_{ℓm} = r̂ × ∇_Ω Y_ℓ^m / √(ℓ(ℓ+1))`,
  and at the two poles, where the formula `eq:surface_gradient` contains `1/sin θ` with
  `sin θ = 0`, they are the continuous extensions (continuity of `Φ_{ℓm}`, `Ψ_{ℓm}` on `S²`).

Assumptions (cited facts and regularity; the labels are those of the thesis).
* Addition theorem, Olver et al. (DLMF) (14.30.9), `eq:AdditionTheoremFact`
  (`lem:addition_theorem`, `eq:addition_theorem`), for all directions `r̂`, `ŝ` with polar angles
  in `(0, π)`:
    `∑_{m=-ℓ}^{ℓ} Y_ℓ^m(r̂) Y_ℓ^m(ŝ)* = (2ℓ+1)/(4π) P_ℓ(⟨r̂, ŝ⟩)`.
* `P_ℓ(1) = 1`, Olver et al. (DLMF) Table 18.6.1.
* Eigenvalue equation, Olver et al. (DLMF) (14.30.11), (14.30.12), for `θ ∈ (0, π)`:
    `Δ_Ω Y_ℓ^m = -ℓ(ℓ+1) Y_ℓ^m`.
* Regularity: every `Y_ℓ^m` is twice continuously differentiable in the coordinates on the
  strip `(0, π) × ℝ` (it is smooth on `S²`; the coordinates are smooth away from the poles).
* Regularity of `def:vsh` at the poles: `Φ_{ℓm}` and `Ψ_{ℓm}` are continuous on `S²`.

Everything else is proved: `⟨r̂, r̂⟩ = 1` (Scalar Sum); the product rule `eq:SphereProductRule`
`Δ_Ω |u|² = u* Δ_Ω u + u Δ_Ω u* + 2 |∇_Ω u|²` for the coordinate formulas, the eigenvalue equation
for `Y_ℓ^{m*}` (real coefficients of `Δ_Ω`), `Δ_Ω` of the constant sum is `0`, the linearity of
`Δ_Ω` over the sum, and the algebra to `eq:GradientDiagonal` (Gradient Sum); the normalization
`eq:PsiDiagonal`, the tangency of `∇_Ω Y_ℓ^m` (`rem:VSHTangential`) and `|r̂ × v| = |v|` for a real
unit vector `r̂` and `v ∈ ℂ³` orthogonal to `r̂` (Normalization); the existence of spherical
coordinates for every `r̂ ∈ S²` and the extension to the poles by continuity.
-/
import ThesisLean.SphereSampling

open Finset Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

namespace Thesis

namespace VSHDiagonal

open SphereSampling

/-! ### Coordinate formulas (`eq:spherical_basis`, `eq:surface_gradient`, `eq:LaplaceBeltrami`) -/

/-- The strip `(0, π) × ℝ` of the coordinates `(θ, φ)` of the points of `S²` except the poles. -/
noncomputable def strip : Set (ℝ × ℝ) := Ioo 0 Real.pi ×ˢ univ

/-- The partial derivative `∂u/∂θ` at `(θ, φ)`. -/
noncomputable def dθ (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ := deriv (fun t => u t φ) θ

/-- The partial derivative `∂u/∂φ` at `(θ, φ)`. -/
noncomputable def dφ (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ := deriv (fun p => u θ p) φ

/-- The Laplace–Beltrami operator in spherical coordinates (`eq:LaplaceBeltrami`),
`Δ_Ω u = (1/sin θ) ∂/∂θ (sin θ ∂u/∂θ) + (1/sin² θ) ∂²u/∂φ²`. -/
noncomputable def laplaceBeltrami (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  ((Real.sin θ : ℂ))⁻¹ * deriv (fun t => (Real.sin t : ℂ) * dθ u t φ) θ +
    ((Real.sin θ : ℂ) ^ 2)⁻¹ * deriv (fun p => dφ u θ p) φ

/-- The unit vector `θ̂ = (cos θ cos φ, cos θ sin φ, -sin θ)` (`eq:spherical_basis`), in `ℂ³`. -/
noncomputable def thetaHat (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  !₂[((Real.cos θ * Real.cos φ : ℝ) : ℂ), ((Real.cos θ * Real.sin φ : ℝ) : ℂ),
    ((-Real.sin θ : ℝ) : ℂ)]

/-- The unit vector `φ̂ = (-sin φ, cos φ, 0)` (`eq:spherical_basis`), in `ℂ³`. -/
noncomputable def phiHat (φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  !₂[((-Real.sin φ : ℝ) : ℂ), ((Real.cos φ : ℝ) : ℂ), 0]

/-- The surface gradient (`eq:surface_gradient`), `∇_Ω u = θ̂ ∂u/∂θ + φ̂ (1/sin θ) ∂u/∂φ`. -/
noncomputable def surfaceGradient (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  dθ u θ φ • thetaHat θ φ + (((Real.sin θ : ℂ))⁻¹ * dφ u θ φ) • phiHat φ

/-- A real vector of `ℝ³` as a vector of `ℂ³`. -/
noncomputable def toC3 (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  !₂[(r 0 : ℂ), (r 1 : ℂ), (r 2 : ℂ)]

/-- The cross product `r × v` of a real vector `r` with `v ∈ ℂ³` (Mathlib's `crossProduct` of the
complexified `r` with `v`). -/
noncomputable def cross (r : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (toC3 r).ofLp v.ofLp)

/-- The normalization factor `1/√(ℓ(ℓ+1))` of `eq:vsh_normalized`, as a complex number. -/
noncomputable def vshNormalization (ℓ : ℕ) : ℂ :=
  (((Real.sqrt ((ℓ : ℝ) * (ℓ + 1)))⁻¹ : ℝ) : ℂ)

theorem thetaHat_apply_zero (θ φ : ℝ) :
    thetaHat θ φ 0 = ((Real.cos θ * Real.cos φ : ℝ) : ℂ) := rfl
theorem thetaHat_apply_one (θ φ : ℝ) :
    thetaHat θ φ 1 = ((Real.cos θ * Real.sin φ : ℝ) : ℂ) := rfl
theorem thetaHat_apply_two (θ φ : ℝ) : thetaHat θ φ 2 = ((-Real.sin θ : ℝ) : ℂ) := rfl
theorem phiHat_apply_zero (φ : ℝ) : phiHat φ 0 = ((-Real.sin φ : ℝ) : ℂ) := rfl
theorem phiHat_apply_one (φ : ℝ) : phiHat φ 1 = ((Real.cos φ : ℝ) : ℂ) := rfl
theorem phiHat_apply_two (φ : ℝ) : phiHat φ 2 = 0 := rfl
theorem toC3_apply_zero (r : EuclideanSpace ℝ (Fin 3)) : toC3 r 0 = (r 0 : ℂ) := rfl
theorem toC3_apply_one (r : EuclideanSpace ℝ (Fin 3)) : toC3 r 1 = (r 1 : ℂ) := rfl
theorem toC3_apply_two (r : EuclideanSpace ℝ (Fin 3)) : toC3 r 2 = (r 2 : ℂ) := rfl

theorem cross_apply_zero (r : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    cross r v 0 = (r 1 : ℂ) * v 2 - (r 2 : ℂ) * v 1 := by
  simp [cross, toC3, cross_apply]

theorem cross_apply_one (r : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    cross r v 1 = (r 2 : ℂ) * v 0 - (r 0 : ℂ) * v 2 := by
  simp [cross, toC3, cross_apply]

theorem cross_apply_two (r : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    cross r v 2 = (r 0 : ℂ) * v 1 - (r 1 : ℂ) * v 0 := by
  simp [cross, toC3, cross_apply]

/-! ### Vector algebra (Normalization step and `rem:VSHTangential`) -/

/-- For a real unit vector `r` and `v ∈ ℂ³` orthogonal to `r`, the cross product with `r`
preserves the Euclidean norm, `|r × v| = |v|`. -/
theorem norm_cross_of_inner_eq_zero (r : EuclideanSpace ℝ (Fin 3)) (hr : ‖r‖ = 1)
    (v : EuclideanSpace ℂ (Fin 3)) (hv : ⟪toC3 r, v⟫_ℂ = 0) : ‖cross r v‖ = ‖v‖ := by
  have hr2 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hr
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at h
    linarith
  -- `⟨r, v⟩ = 0` in components, for the real and the imaginary parts of `v`
  have hv' : (r 0 : ℂ) * v 0 + (r 1 : ℂ) * v 1 + (r 2 : ℂ) * v 2 = 0 := by
    rw [← hv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, toC3_apply_zero,
      toC3_apply_one, toC3_apply_two, Complex.conj_ofReal]
    ring
  have hre := congrArg Complex.re hv'
  have him := congrArg Complex.im hv'
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
  -- Lagrange's identity `|r × v|² = |r|²|v|² - |⟨r, v⟩|²` in components
  have hsq : ‖cross r v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, cross_apply_zero, cross_apply_one, cross_apply_two]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    linear_combination
      ((v 0).re ^ 2 + (v 1).re ^ 2 + (v 2).re ^ 2 + (v 0).im ^ 2 + (v 1).im ^ 2 +
        (v 2).im ^ 2) * hr2 -
      (r 0 * (v 0).re + r 1 * (v 1).re + r 2 * (v 2).re) * hre -
      (r 0 * (v 0).im + r 1 * (v 1).im + r 2 * (v 2).im) * him
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- `|a θ̂ + b φ̂|² = |a|² + |b|²`, since `θ̂` and `φ̂` are orthonormal. -/
theorem norm_sq_thetaHat_phiHat (θ φ : ℝ) (a b : ℂ) :
    ‖a • thetaHat θ φ + b • phiHat φ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, thetaHat_apply_zero,
    thetaHat_apply_one, thetaHat_apply_two, phiHat_apply_zero, phiHat_apply_one,
    phiHat_apply_two, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    add_zero, zero_add]
  linear_combination
    ((a.re * a.re + a.im * a.im) * Real.cos θ ^ 2 + b.re * b.re + b.im * b.im) *
        Real.sin_sq_add_cos_sq φ +
      (a.re * a.re + a.im * a.im) * Real.sin_sq_add_cos_sq θ

/-- Tangency (`rem:VSHTangential`): `r̂` is orthogonal to every combination `a θ̂ + b φ̂`. -/
theorem inner_thetaHat_phiHat (θ φ : ℝ) (a b : ℂ) :
    ⟪toC3 (sphericalPoint θ φ), a • thetaHat θ φ + b • phiHat φ⟫_ℂ = 0 := by
  have h1 : ⟪toC3 (sphericalPoint θ φ), thetaHat θ φ⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, toC3_apply_zero,
      toC3_apply_one, toC3_apply_two, thetaHat_apply_zero, thetaHat_apply_one,
      thetaHat_apply_two, sphericalPoint_apply_zero, sphericalPoint_apply_one,
      sphericalPoint_apply_two, Complex.conj_ofReal]
    norm_cast
    linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq φ
  have h2 : ⟪toC3 (sphericalPoint θ φ), phiHat φ⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, toC3_apply_zero,
      toC3_apply_one, toC3_apply_two, phiHat_apply_zero, phiHat_apply_one,
      phiHat_apply_two, sphericalPoint_apply_zero, sphericalPoint_apply_one,
      sphericalPoint_apply_two, Complex.conj_ofReal]
    norm_cast
    ring
  rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2, mul_zero, mul_zero, add_zero]

/-! ### Regularity in one coordinate -/

theorem contDiffOn_theta {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip) (φ : ℝ) :
    ContDiffOn ℝ 2 (fun t => u t φ) (Ioo 0 Real.pi) :=
  hu.comp (f := fun t : ℝ => (t, φ)) (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ ht => ⟨ht, mem_univ _⟩)

theorem contDiff_phi {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) : ContDiffOn ℝ 2 (fun p => u θ p) univ :=
  hu.comp (f := fun p : ℝ => (θ, p)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨hθ, mem_univ _⟩)

/-- A function of one variable that is `C²` on an open set is differentiable there, and so is its
derivative. -/
theorem differentiableAt_of_contDiffOn {g : ℝ → ℂ} {U : Set ℝ} (hg : ContDiffOn ℝ 2 g U)
    (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x := by
  refine ⟨(hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp), ?_⟩
  have h1 : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  exact (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem reg_theta {u : ℝ → ℝ → ℂ} (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun s => u s φ) t) ∧
      DifferentiableAt ℝ (deriv (fun s => u s φ)) θ := by
  have hg := contDiffOn_theta hu φ
  refine ⟨?_, (differentiableAt_of_contDiffOn hg isOpen_Ioo hθ).2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  exact (differentiableAt_of_contDiffOn hg isOpen_Ioo ht).1

theorem reg_phi {u : ℝ → ℝ → ℂ} (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (p : ℝ) :
    DifferentiableAt ℝ (fun q => u θ q) p ∧ DifferentiableAt ℝ (deriv (fun q => u θ q)) p :=
  differentiableAt_of_contDiffOn (contDiff_phi hu hθ) isOpen_univ (mem_univ p)

theorem contDiffOn_mul_conj {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2 * conj (u q.1 q.2)) strip := by
  have hc : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => conj (u q.1 q.2)) strip :=
    (Complex.conjCLE.contDiff.comp_contDiffOn hu).congr
      (fun q _ => (Complex.conjCLE_apply _).symm)
  exact hu.mul hc

/-! ### Derivatives of `u u*` in one coordinate -/

theorem hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => conj (f s)) (conj f') x := by
  simpa using h.star

theorem deriv_conj' (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun s => conj (f s)) x = conj (deriv f x) := by
  simpa using (deriv.star (f := f) (x := x))

/-- `(g g*)' = g' g* + g g*'` at a point where `g` is differentiable. -/
theorem deriv_mul_conj {g : ℝ → ℂ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun s => g s * conj (g s)) x = deriv g x * conj (g x) + g x * conj (deriv g x) :=
  (hg.hasDerivAt.mul (hasDerivAt_conj hg.hasDerivAt)).deriv

/-- `(g g*)'' = g'' g* + 2 g' g*' + g g*''`. -/
theorem hasDerivAt_deriv_mul_conj {g : ℝ → ℂ} {x : ℝ}
    (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t) (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (fun t => deriv (fun s => g s * conj (g s)) t)
      (deriv (deriv g) x * conj (g x) + 2 * (deriv g x * conj (deriv g x)) +
        g x * conj (deriv (deriv g) x)) x := by
  have heq : (fun t => deriv (fun s => g s * conj (g s)) t) =ᶠ[𝓝 x]
      fun t => deriv g t * conj (g t) + g t * conj (deriv g t) := by
    filter_upwards [hg] with t ht
    exact deriv_mul_conj ht
  have hd := hg.self_of_nhds.hasDerivAt
  have hd' := hg'.hasDerivAt
  have h := (hd'.mul (hasDerivAt_conj hd)).add (hd.mul (hasDerivAt_conj hd'))
  convert h.congr_of_eventuallyEq heq using 1
  ring

/-! ### The Laplace–Beltrami operator -/

/-- `Δ_Ω` has real coefficients: `Δ_Ω u* = (Δ_Ω u)*`. -/
theorem laplaceBeltrami_conj (u : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    laplaceBeltrami (fun t p => conj (u t p)) θ φ = conj (laplaceBeltrami u θ φ) := by
  have e1 : (fun t => (Real.sin t : ℂ) * dθ (fun t p => conj (u t p)) t φ) =
      fun t => conj ((Real.sin t : ℂ) * dθ u t φ) := by
    funext t
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg _ (deriv_conj' (fun s => u s φ) t)
  have e2 : (fun p => dφ (fun t p => conj (u t p)) θ p) = fun p => conj (dφ u θ p) :=
    funext fun p => deriv_conj' (fun q => u θ q) p
  unfold laplaceBeltrami
  rw [e1, e2, deriv_conj', deriv_conj']
  simp only [map_add, map_mul, map_inv₀, map_pow, Complex.conj_ofReal]

/-- `Δ_Ω` of a function that is constant on the strip vanishes. -/
theorem laplaceBeltrami_eq_zero_of_const (f : ℝ → ℝ → ℂ) (c : ℂ)
    (hf : ∀ t ∈ Ioo 0 Real.pi, ∀ p, f t p = c) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    laplaceBeltrami f θ φ = 0 := by
  have h1 : (fun t => (Real.sin t : ℂ) * dθ f t φ) =ᶠ[𝓝 θ] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    have : (fun s => f s φ) =ᶠ[𝓝 t] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hf s hs φ
    show (Real.sin t : ℂ) * deriv (fun s => f s φ) t = 0
    rw [this.deriv_eq, deriv_const, mul_zero]
  have h2 : (fun p => dφ f θ p) = fun _ => 0 := by
    funext p
    have : (fun q => f θ q) = fun _ => c := funext fun q => hf θ hθ q
    show deriv (fun q => f θ q) p = 0
    rw [this, deriv_const]
  unfold laplaceBeltrami
  rw [h1.deriv_eq, h2, deriv_const, deriv_const, mul_zero, mul_zero, add_zero]

/-- `Δ_Ω` is linear over finite sums of `C²` functions. -/
theorem laplaceBeltrami_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ → ℂ)
    (hf : ∀ i ∈ S, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f i q.1 q.2) strip) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    laplaceBeltrami (fun t p => ∑ i ∈ S, f i t p) θ φ = ∑ i ∈ S, laplaceBeltrami (f i) θ φ := by
  have hs : ∀ x, HasDerivAt (fun t => (Real.sin t : ℂ)) (Real.cos x : ℂ) x :=
    fun x => (Real.hasDerivAt_sin x).ofReal_comp
  have hT : ∀ᶠ t in 𝓝 θ, ∀ i ∈ S, DifferentiableAt ℝ (fun s => f i s φ) t := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => (reg_theta (hf i hi) hθ φ).1
  have h1 : (fun t => (Real.sin t : ℂ) * dθ (fun t p => ∑ i ∈ S, f i t p) t φ) =ᶠ[𝓝 θ]
      fun t => ∑ i ∈ S, (Real.sin t : ℂ) * dθ (f i) t φ := by
    filter_upwards [hT] with t ht
    rw [← Finset.mul_sum]
    exact congrArg _ (deriv_fun_sum ht)
  have h2 : (fun p => dφ (fun t p => ∑ i ∈ S, f i t p) θ p) = fun p => ∑ i ∈ S, dφ (f i) θ p :=
    funext fun p => deriv_fun_sum fun i hi => (reg_phi (hf i hi) hθ p).1
  unfold laplaceBeltrami
  rw [h1.deriv_eq, h2, deriv_fun_sum, deriv_fun_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · exact fun i hi => (reg_phi (hf i hi) hθ φ).2
  · exact fun i hi => ((hs θ).mul (reg_theta (hf i hi) hθ φ).2.hasDerivAt).differentiableAt

/-- The product rule `eq:SphereProductRule`, `Δ_Ω |u|² = u* Δ_Ω u + u Δ_Ω u* + 2 |∇_Ω u|²`, for
`u` twice continuously differentiable on the strip. -/
theorem laplaceBeltrami_mul_conj {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) strip) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    laplaceBeltrami (fun t p => u t p * conj (u t p)) θ φ =
      conj (u θ φ) * laplaceBeltrami u θ φ +
        u θ φ * laplaceBeltrami (fun t p => conj (u t p)) θ φ +
        2 * ((‖surfaceGradient u θ φ‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hg, hg'⟩ := reg_theta hu hθ φ
  have hs : HasDerivAt (fun t => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have hsθ : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  -- the derivatives in `θ`
  have hT : deriv (fun t => (Real.sin t : ℂ) * dθ (fun t p => u t p * conj (u t p)) t φ) θ =
      (Real.cos θ : ℂ) * (deriv (fun s => u s φ) θ * conj (u θ φ) +
          u θ φ * conj (deriv (fun s => u s φ) θ)) +
        (Real.sin θ : ℂ) * (deriv (deriv (fun s => u s φ)) θ * conj (u θ φ) +
          2 * (deriv (fun s => u s φ) θ * conj (deriv (fun s => u s φ) θ)) +
          u θ φ * conj (deriv (deriv (fun s => u s φ)) θ)) := by
    rw [← deriv_mul_conj hg.self_of_nhds]
    exact (hs.mul (hasDerivAt_deriv_mul_conj hg hg')).deriv
  have hTu : deriv (fun t => (Real.sin t : ℂ) * dθ u t φ) θ =
      (Real.cos θ : ℂ) * deriv (fun s => u s φ) θ +
        (Real.sin θ : ℂ) * deriv (deriv (fun s => u s φ)) θ :=
    (hs.mul hg'.hasDerivAt).deriv
  have e1 : (fun t => (Real.sin t : ℂ) * dθ (fun t p => conj (u t p)) t φ) =
      fun t => (Real.sin t : ℂ) * conj (deriv (fun s => u s φ) t) :=
    funext fun t => congrArg _ (deriv_conj' (fun s => u s φ) t)
  have hTc : deriv (fun t => (Real.sin t : ℂ) * dθ (fun t p => conj (u t p)) t φ) θ =
      (Real.cos θ : ℂ) * conj (deriv (fun s => u s φ) θ) +
        (Real.sin θ : ℂ) * conj (deriv (deriv (fun s => u s φ)) θ) := by
    rw [e1]
    exact (hs.mul (hasDerivAt_conj hg'.hasDerivAt)).deriv
  -- the derivatives in `φ`
  have hP : deriv (fun p => dφ (fun t p => u t p * conj (u t p)) θ p) φ =
      deriv (deriv (fun q => u θ q)) φ * conj (u θ φ) +
        2 * (deriv (fun q => u θ q) φ * conj (deriv (fun q => u θ q) φ)) +
        u θ φ * conj (deriv (deriv (fun q => u θ q)) φ) :=
    (hasDerivAt_deriv_mul_conj (Eventually.of_forall fun p => (reg_phi hu hθ p).1)
      (reg_phi hu hθ φ).2).deriv
  have e2 : (fun p => dφ (fun t p => conj (u t p)) θ p) =
      fun p => conj (deriv (fun q => u θ q) p) :=
    funext fun p => deriv_conj' (fun q => u θ q) p
  have hPc : deriv (fun p => dφ (fun t p => conj (u t p)) θ p) φ =
      conj (deriv (deriv (fun q => u θ q)) φ) := by
    rw [e2, deriv_conj']
  have hPu : deriv (fun p => dφ u θ p) φ = deriv (deriv (fun q => u θ q)) φ := rfl
  -- the surface gradient
  have hG : ((‖surfaceGradient u θ φ‖ ^ 2 : ℝ) : ℂ) =
      deriv (fun s => u s φ) θ * conj (deriv (fun s => u s φ) θ) +
        ((Real.sin θ : ℂ))⁻¹ * deriv (fun q => u θ q) φ *
          (((Real.sin θ : ℂ))⁻¹ * conj (deriv (fun q => u θ q) φ)) := by
    rw [surfaceGradient, norm_sq_thetaHat_phiHat, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.mul_conj', map_mul, map_inv₀,
      Complex.conj_ofReal]
    rfl
  unfold laplaceBeltrami
  rw [hT, hTu, hTc, hP, hPc, hPu, hG]
  field_simp
  ring

/-! ### The proof steps -/

/-- **Scalar Sum** (`eq:ScalarDiagonal`): `∑_m Y_ℓ^m(r̂) Y_ℓ^m(r̂)* = (2ℓ+1)/(4π)`, from the
addition theorem (`eq:AdditionTheoremFact`), `⟨r̂, r̂⟩ = 1` and `P_ℓ(1) = 1`. -/
theorem scalarSum (ℓ : ℕ) (Y : ℤ → ℝ → ℝ → ℂ) (P : ℝ → ℝ)
    (haddition : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ, ∀ θ' ∈ Ioo 0 Real.pi, ∀ φ',
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ' φ') =
        (((2 * ℓ + 1) / (4 * Real.pi) *
          P ⟪sphericalPoint θ φ, sphericalPoint θ' φ'⟫_ℝ : ℝ) : ℂ))
    (hP1 : P 1 = 1) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ φ) =
      (((2 * ℓ + 1) / (4 * Real.pi) : ℝ) : ℂ) := by
  rw [haddition θ hθ φ θ hθ φ, real_inner_self_eq_norm_sq, norm_sphericalPoint, one_pow, hP1,
    mul_one]

/-- **Gradient Sum** (`eq:GradientSumBalance`, `eq:GradientDiagonal`):
`∑_m |∇_Ω Y_ℓ^m(r̂)|² = ℓ(ℓ+1) (2ℓ+1)/(4π)` for `r̂` with polar angle `θ ∈ (0, π)`. -/
theorem gradientSum (ℓ : ℕ) (Y : ℤ → ℝ → ℝ → ℂ) (P : ℝ → ℝ)
    (hreg : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => Y m q.1 q.2) strip)
    (haddition : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ, ∀ θ' ∈ Ioo 0 Real.pi, ∀ φ',
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ' φ') =
        (((2 * ℓ + 1) / (4 * Real.pi) *
          P ⟪sphericalPoint θ φ, sphericalPoint θ' φ'⟫_ℝ : ℝ) : ℂ))
    (hP1 : P 1 = 1)
    (heigen : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ,
      laplaceBeltrami (Y m) θ φ = -((ℓ : ℂ) * (ℓ + 1)) * Y m θ φ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖surfaceGradient (Y m) θ φ‖ ^ 2 =
      ℓ * (ℓ + 1) * ((2 * ℓ + 1) / (4 * Real.pi)) := by
  -- `eq:GradientSumBalance`: `Δ_Ω` of the constant sum `eq:ScalarDiagonal` is zero, and the
  -- product rule `eq:SphereProductRule` with the eigenvalue equation evaluates it.
  have hbal : (0 : ℂ) = -(2 * ((ℓ : ℂ) * (ℓ + 1))) * (((2 * ℓ + 1) / (4 * Real.pi) : ℝ) : ℂ) +
      2 * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ((‖surfaceGradient (Y m) θ φ‖ ^ 2 : ℝ) : ℂ) := by
    calc (0 : ℂ)
        = laplaceBeltrami (fun t p => ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m t p * conj (Y m t p)) θ φ :=
          (laplaceBeltrami_eq_zero_of_const _ _
            (fun t ht p => scalarSum ℓ Y P haddition hP1 ht p) hθ φ).symm
      _ = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
            laplaceBeltrami (fun t p => Y m t p * conj (Y m t p)) θ φ :=
          laplaceBeltrami_sum _ (fun m t p => Y m t p * conj (Y m t p))
            (fun m hm => contDiffOn_mul_conj (hreg m hm)) hθ φ
      _ = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, (conj (Y m θ φ) * laplaceBeltrami (Y m) θ φ +
            Y m θ φ * laplaceBeltrami (fun t p => conj (Y m t p)) θ φ +
            2 * ((‖surfaceGradient (Y m) θ φ‖ ^ 2 : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun m hm => laplaceBeltrami_mul_conj (hreg m hm) hθ φ
      _ = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, (-(2 * ((ℓ : ℂ) * (ℓ + 1))) * (Y m θ φ * conj (Y m θ φ)) +
            2 * ((‖surfaceGradient (Y m) θ φ‖ ^ 2 : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [laplaceBeltrami_conj, heigen m hm θ hθ φ]
          simp only [map_neg, map_mul, map_add, map_natCast, map_one]
          ring
      _ = -(2 * ((ℓ : ℂ) * (ℓ + 1))) * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ φ) +
            2 * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ((‖surfaceGradient (Y m) θ φ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by rw [scalarSum ℓ Y P haddition hP1 hθ φ]
  -- `eq:GradientDiagonal`: solve for the sum of the surface gradients.
  have h : ((∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖surfaceGradient (Y m) θ φ‖ ^ 2 : ℝ) : ℂ) =
      ((ℓ * (ℓ + 1) * ((2 * ℓ + 1) / (4 * Real.pi)) : ℝ) : ℂ) := by
    push_cast at hbal ⊢
    linear_combination (-1 / 2 : ℂ) * hbal
  exact_mod_cast h

/-- `|v / √(ℓ(ℓ+1))|² = |v|² / (ℓ(ℓ+1))`. -/
theorem norm_sq_vshNormalization_smul (ℓ : ℕ) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖vshNormalization ℓ • v‖ ^ 2 = ((ℓ : ℝ) * (ℓ + 1))⁻¹ * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, vshNormalization, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity)]

/-- **Normalization** (`eq:PsiDiagonal`) at a point with polar angle `θ ∈ (0, π)`, in the
coordinate formulas `Ψ_{ℓm} = ∇_Ω Y_ℓ^m / √(ℓ(ℓ+1))`, `Φ_{ℓm} = r̂ × ∇_Ω Y_ℓ^m / √(ℓ(ℓ+1))`. -/
theorem vshDiagonal_coords (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (Y : ℤ → ℝ → ℝ → ℂ) (P : ℝ → ℝ)
    (hreg : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => Y m q.1 q.2) strip)
    (haddition : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ, ∀ θ' ∈ Ioo 0 Real.pi, ∀ φ',
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ' φ') =
        (((2 * ℓ + 1) / (4 * Real.pi) *
          P ⟪sphericalPoint θ φ, sphericalPoint θ' φ'⟫_ℝ : ℝ) : ℂ))
    (hP1 : P 1 = 1)
    (heigen : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ,
      laplaceBeltrami (Y m) θ φ = -((ℓ : ℂ) * (ℓ + 1)) * Y m θ φ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        ‖vshNormalization ℓ • cross (sphericalPoint θ φ) (surfaceGradient (Y m) θ φ)‖ ^ 2 =
      (2 * ℓ + 1) / (4 * Real.pi) ∧
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖vshNormalization ℓ • surfaceGradient (Y m) θ φ‖ ^ 2 =
      (2 * ℓ + 1) / (4 * Real.pi) := by
  have hlam : (ℓ : ℝ) * (ℓ + 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr hℓ).ne' (by positivity)
  -- `eq:PsiDiagonal`
  have hΨ : ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖vshNormalization ℓ • surfaceGradient (Y m) θ φ‖ ^ 2 =
      (2 * ℓ + 1) / (4 * Real.pi) := by
    simp only [norm_sq_vshNormalization_smul]
    rw [← Finset.mul_sum, gradientSum ℓ Y P hreg haddition hP1 heigen hθ φ, ← mul_assoc,
      inv_mul_cancel₀ hlam, one_mul]
  -- `|Φ_{ℓm}(r̂)| = |Ψ_{ℓm}(r̂)|`, since `∇_Ω Y_ℓ^m(r̂) ⊥ r̂` (`rem:VSHTangential`)
  refine ⟨?_, hΨ⟩
  rw [← hΨ]
  refine Finset.sum_congr rfl fun m _ => ?_
  have htan : ⟪toC3 (sphericalPoint θ φ), surfaceGradient (Y m) θ φ⟫_ℂ = 0 :=
    inner_thetaHat_phiHat θ φ _ _
  rw [norm_smul, norm_smul, norm_cross_of_inner_eq_zero _ (norm_sphericalPoint θ φ) _ htan]

/-! ### Every point of `S²`: spherical coordinates and the poles -/

theorem continuous_sphericalPoint (φ : ℝ) : Continuous fun t => sphericalPoint t φ := by
  unfold sphericalPoint
  fun_prop

/-- Every `r̂ ∈ S²` has spherical coordinates `θ ∈ [0, π]` and `φ` (`eq:spherical_coords`). -/
theorem exists_sphericalCoords (r : EuclideanSpace ℝ (Fin 3)) (hr : ‖r‖ = 1) :
    ∃ θ ∈ Icc 0 Real.pi, ∃ φ, sphericalPoint θ φ = r := by
  have hr2 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hr
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at h
    linarith
  have hz : |r 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  set w : ℂ := ⟨r 0, r 1⟩ with hw
  refine ⟨Real.arccos (r 2), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Complex.arg w, ?_⟩
  have hsin : Real.sin (Real.arccos (r 2)) = ‖w‖ := by
    have h1 : 0 ≤ Real.sin (Real.arccos (r 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have h2 : Real.sin (Real.arccos (r 2)) ^ 2 = ‖w‖ ^ 2 := by
      rw [Real.sin_sq, Real.cos_arccos hz1 hz2, Complex.sq_norm, hw, Complex.normSq_mk]
      linear_combination -hr2
    exact (pow_left_inj₀ h1 (norm_nonneg _) two_ne_zero).mp h2
  have e0 : sphericalPoint (Real.arccos (r 2)) (Complex.arg w) 0 = r 0 := by
    rw [sphericalPoint_apply_zero, hsin, Complex.norm_mul_cos_arg]
  have e1 : sphericalPoint (Real.arccos (r 2)) (Complex.arg w) 1 = r 1 := by
    rw [sphericalPoint_apply_one, hsin, Complex.norm_mul_sin_arg]
  have e2 : sphericalPoint (Real.arccos (r 2)) (Complex.arg w) 2 = r 2 := by
    rw [sphericalPoint_apply_two, Real.cos_arccos hz1 hz2]
  ext i
  fin_cases i
  exacts [e0, e1, e2]

/-- A function that is continuous on `S²` and takes the value `c` at every point with polar
angle in `(0, π)` takes the value `c` at every point of `S²`, the poles included. -/
theorem eq_on_sphere_of_eq_on_strip (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hF : ContinuousOn F (Metric.sphere 0 1)) (c : ℝ)
    (hc : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ, F (sphericalPoint θ φ) = c)
    (r : EuclideanSpace ℝ (Fin 3)) (hr : r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    F r = c := by
  obtain ⟨θ₀, hθ₀, φ₀, rfl⟩ := exists_sphericalCoords r (by simpa using hr)
  have hne : (𝓝[Ioo 0 Real.pi] θ₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; exact hθ₀)
  have hmem : ∀ t, sphericalPoint t φ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun t => by simp [norm_sphericalPoint]
  have hlim : Tendsto (fun t => sphericalPoint t φ₀) (𝓝[Ioo 0 Real.pi] θ₀)
      (𝓝[Metric.sphere 0 1] (sphericalPoint θ₀ φ₀)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_sphericalPoint φ₀).tendsto θ₀).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall hmem⟩
  have h1 := ((hF _ (hmem θ₀)).tendsto).comp hlim
  have h2 : Tendsto (fun t => F (sphericalPoint t φ₀)) (𝓝[Ioo 0 Real.pi] θ₀) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hc t ht φ₀).symm)
  exact tendsto_nhds_unique h1 h2

end VSHDiagonal

open VSHDiagonal SphereSampling

/-- **Lemma (Vector Spherical Harmonics on the Diagonal)**, `cor:SincKernelDiagonal`
(`eq:SincKernelDiagonal`).

For `ℓ ≥ 1` and every `r̂ ∈ S²`,
`∑_{m=-ℓ}^{ℓ} |Φ_{ℓm}(r̂)|² = ∑_{m=-ℓ}^{ℓ} |Ψ_{ℓm}(r̂)|² = (2ℓ+1)/(4π)`. -/
theorem vshDiagonal (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (Y : ℤ → ℝ → ℝ → ℂ) (P : ℝ → ℝ)
    (Φ Ψ : ℤ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    -- regularity: `Y_ℓ^m` is `C²` in the coordinates `(θ, φ) ∈ (0, π) × ℝ`
    (hreg : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => Y m q.1 q.2) strip)
    -- addition theorem, Olver et al. (14.30.9) (`eq:AdditionTheoremFact`)
    (haddition : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ, ∀ θ' ∈ Ioo 0 Real.pi, ∀ φ',
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Y m θ φ * conj (Y m θ' φ') =
        (((2 * ℓ + 1) / (4 * Real.pi) *
          P ⟪sphericalPoint θ φ, sphericalPoint θ' φ'⟫_ℝ : ℝ) : ℂ))
    -- `P_ℓ(1) = 1`, Olver et al. Table 18.6.1
    (hP1 : P 1 = 1)
    -- eigenvalue equation, Olver et al. (14.30.11), (14.30.12)
    (heigen : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ,
      laplaceBeltrami (Y m) θ φ = -((ℓ : ℂ) * (ℓ + 1)) * Y m θ φ)
    -- `def:vsh` (`eq:vsh`, `eq:vsh_normalized`, `eq:surface_gradient`) away from the poles
    (hΨ : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ,
      Ψ m (sphericalPoint θ φ) = vshNormalization ℓ • surfaceGradient (Y m) θ φ)
    (hΦ : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ,
      Φ m (sphericalPoint θ φ) =
        vshNormalization ℓ • cross (sphericalPoint θ φ) (surfaceGradient (Y m) θ φ))
    -- `def:vsh` at the poles: `Φ_{ℓm}` and `Ψ_{ℓm}` are continuous on `S²`
    (hΦcont : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ContinuousOn (Φ m) (Metric.sphere 0 1))
    (hΨcont : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ContinuousOn (Ψ m) (Metric.sphere 0 1))
    (r : EuclideanSpace ℝ (Fin 3)) (hr : r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Φ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi) ∧
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Ψ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi) := by
  have hcoords := fun {θ} (hθ : θ ∈ Ioo 0 Real.pi) φ =>
    vshDiagonal_coords ℓ hℓ Y P hreg haddition hP1 heigen hθ φ
  constructor
  · refine eq_on_sphere_of_eq_on_strip (fun r => ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Φ m r‖ ^ 2)
      (continuousOn_finsetSum _ fun m hm => (hΦcont m hm).norm.pow 2) _ (fun θ hθ φ => ?_) r hr
    have e : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Φ m (sphericalPoint θ φ)‖ ^ 2 =
        ‖vshNormalization ℓ • cross (sphericalPoint θ φ) (surfaceGradient (Y m) θ φ)‖ ^ 2 :=
      fun m hm => by rw [hΦ m hm θ hθ φ]
    rw [Finset.sum_congr rfl e]
    exact (hcoords hθ φ).1
  · refine eq_on_sphere_of_eq_on_strip (fun r => ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Ψ m r‖ ^ 2)
      (continuousOn_finsetSum _ fun m hm => (hΨcont m hm).norm.pow 2) _ (fun θ hθ φ => ?_) r hr
    have e : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖Ψ m (sphericalPoint θ φ)‖ ^ 2 =
        ‖vshNormalization ℓ • surfaceGradient (Y m) θ φ‖ ^ 2 :=
      fun m hm => by rw [hΨ m hm θ hθ φ]
    rw [Finset.sum_congr rfl e]
    exact (hcoords hθ φ).2

end Thesis
