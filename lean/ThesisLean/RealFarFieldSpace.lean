/-
Lemma (Real Far-Field Space as a Hilbert Space), proofs/10_OptimalExponentFF.tex,
label `lem:RealFarFieldSpace`.

The real far-field space `H_∞^ℝ` (`def:RealFarFieldSpace`) is a real Hilbert space, and every
`F ∈ H_∞` satisfies
  `⟨F, F⟩_{H_∞^ℝ} = ‖F‖²_{H_∞}`.                                               (`eq:RealNorm`)
For every nonempty set `C ⊆ H_∞` and every `ε > 0`, the minimax code length `L(ε, C)`
(`def:CodeLength`) and the covering number `N(ε; C)` (`def:CoveringNumber`) are the same in
`H_∞` and in `H_∞^ℝ`, and `C` is compact in `H_∞` if and only if it is compact in `H_∞^ℝ`.

Lemma (Far Fields as an Ellipsoid with Real Coefficients), same file,
label `lem:FarFieldRealEllipsoid`.

Let `a, k, Z ∈ ℝ_{>0}`.  Then there exist an orthonormal sequence `(e_j)` in `H_∞^ℝ`, a sequence
`(τ_j)` of real numbers with `τ_1 ≥ τ_2 ≥ … > 0` and `τ_j → 0` (`eq:FFRealSemiAxes`), and a
sequence `(ℓ_j)` of positive integers such that
  (i)   the set `FF(B_J)` of far fields is the ellipsoid in `H_∞^ℝ` with semi axes `τ_j` along
        `e_j` (`def:Ellipsoid`);
  (ii)  `τ_j = σ^TE_{ℓ_j}` or `τ_j = σ^TM_{ℓ_j}` for every `j` (`eq:FFRealDegree`);
  (iii) `#{j : ℓ_j = ℓ} = 4(2ℓ+1)` for every `ℓ ∈ ℕ`.

Modelling.
* The far-field space `H_∞` is an abstract complex Hilbert space `F`, as in
  `ThesisLean/SingleIndexInterpError.lean`.  The real far-field space `H_∞^ℝ`
  (`def:RealFarFieldSpace`) is the type synonym `RealFarFieldSpace F` of `F`: the same elements
  (`ofFF : F ≃ RealFarFieldSpace F` is the identity), the same addition, the multiplication by
  real numbers `t • F = (t : ℂ) • F` (`eq:RealFarFieldOperations`, lemma `ofFF_smul`), and the
  inner product `⟨F₁, F₂⟩_{H_∞^ℝ} = Re ⟨F₁, F₂⟩_{H_∞}` (`eq:RealInnerProduct`, lemma `inner_ofFF`).
  The norm of `H_∞^ℝ` is the norm induced by this inner product (Mathlib's
  `InnerProductSpace.Core`); the axioms of a real inner product (symmetry, additivity,
  homogeneity over `ℝ`, positive definiteness) are proved in `instCore`.
* Code length, covering number and the ellipsoid are those of `ThesisLean/CodeLength.lean`,
  `ThesisLean/CodeLengthCovering.lean` and `ThesisLean/DecayAndFFExponent.lean` (`ellipsoid`,
  `IsSemiAxes`).  The transfer of code length, covering number and compactness holds without
  the assumptions "nonempty" and "ε > 0", which are therefore omitted.  The sets of `H_∞^ℝ`
  are written as images `ofFF '' C` of sets `C ⊆ H_∞`.
* Modes, numberings and triples are those of `lem:FarFieldSingleIndex` in
  `ThesisLean/SingleIndexInterpError.lean` (`Mode`, numberings `ℕ+ ≃ Mode`, `Mode.sel`).  The far
  field operator is `T : E →L[ℂ] F` with the space of current densities `E`, and the set of far
  fields is `FF(B_J) = T '' closedBall 0 1` (`def:far_field_set`, `def:currents`).
* The index `j ∈ ℕ = {1, 2, …}` of the thesis is `j - 1` in Lean (as in `ellipsoid`), so the
  directions `e_{2n-1} = u_n`, `e_{2n} = i u_n` of `eq:FFRealCoordinates` are `e (2n) = u_{n+1}`,
  `e (2n+1) = i u_{n+1}` in Lean.

Assumptions (results of other thesis statements, not formalized, and the formulas of Olver
et al. (DLMF) needed for the Lean form of `cor:FFSingularValuesGeometric`).
For `lem:RealFarFieldSpace`: none (`F` is a complex Hilbert space).
For `lem:FarFieldRealEllipsoid`:
* `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric` with `q = 1/2`) is used in its Lean form
  `ffSingularValuesGeometric` (`ThesisLean/FFSingularValueBounds.lean`), so its hypotheses are
  hypotheses here: Olver et al. (10.47.3) (`hjJ`), (10.14.4) (`hJ`), `eq:xf_derivative`
  (`hrec`, proved as `lem:BesselRecurrence`, with Olver et al. (10.51.2)), `lem:MultipoleNorms`
  (`hM`, `hN`: `eq:norm_M_reg`, `eq:norm_N_reg`) and `thm:FFSingularValues` (`hσTE`, `hσTM`:
  `eq:FF_sv_TE`, `eq:FF_sv_TM`).
* `thm:FFSingularValues`: the singular values `σ^TE_ℓ, σ^TM_ℓ` are positive (`hpos`).
* `lem:FarFieldSingleIndex` is used in its Lean form `farFieldSingleIndex` for the
  orthonormality of the left singular vectors `u_n`; its hypotheses are hypotheses here:
  `thm:FFSingularValues` (`hTE`, `hTM`: `eq:FF_svd`; `hv`: the right singular vectors are
  orthonormal) and `lem:vsh_orthonormal` (`hu`: the left singular vectors form a Hilbert basis).
* `cor:FarFieldEllipsoid` (`eq:FarFieldEllipsoid`, `hFF`): for every numbering `ν` of the modes,
  `FF(B_J) = {∑ₙ xₙ σₙ uₙ : xₙ ∈ ℂ, ∑ₙ |xₙ|² ≤ 1}` (with square-summable `x` and an
  unconditionally convergent series).
Everything else is proved: the existence of a numbering with nonincreasing singular values
(from the positivity and `eq:FFSVGeometric`: only finitely many modes have a singular value
`≥ δ` for `δ > 0`), `eq:FFRealSemiAxes`, the orthonormality `eq:FFRealOrthonormal`, the
splitting `eq:FFRealSplit` with the convergence of the split series, property (i), and the
counting of the semi axes of a given degree in (ii), (iii) (there are `2(2ℓ+1)` modes of
degree `ℓ`).
-/
import ThesisLean.DecayAndFFExponent
import ThesisLean.SingleIndexInterpError

open Filter Topology Set Complex

namespace Thesis

/-! ### The real far-field space (`def:RealFarFieldSpace`) -/

/-- The real far-field space `H_∞^ℝ` (`def:RealFarFieldSpace`): the elements of the far-field
space `F = H_∞`, regarded as a vector space over `ℝ`. -/
def RealFarFieldSpace (F : Type*) : Type _ := F

namespace RealFarFieldSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- An element of `H_∞` regarded as an element of `H_∞^ℝ` (the identity map). -/
def ofFF : F ≃ RealFarFieldSpace F := Equiv.refl F

/-- The pointwise addition (`eq:RealFarFieldOperations`): that of `H_∞`. -/
instance instAddCommGroup : AddCommGroup (RealFarFieldSpace F) :=
  inferInstanceAs (AddCommGroup F)

/-- The multiplication by real numbers (`eq:RealFarFieldOperations`): `t • F = (t : ℂ) • F`. -/
instance instModule : Module ℝ (RealFarFieldSpace F) :=
  Module.compHom F Complex.ofRealHom

omit [InnerProductSpace ℂ F] in
theorem ofFF_add (x y : F) : ofFF (x + y) = ofFF x + ofFF y := rfl

theorem ofFF_smul (t : ℝ) (x : F) : t • ofFF x = ofFF ((t : ℂ) • x) := rfl

/-- The inner product `⟨F₁, F₂⟩_{H_∞^ℝ} = Re ⟨F₁, F₂⟩_{H_∞}` (`eq:RealInnerProduct`) and the
proof that it is a real inner product: symmetric, additive and homogeneous over `ℝ` in the first
argument, and positive definite. -/
noncomputable instance instCore : InnerProductSpace.Core ℝ (RealFarFieldSpace F) where
  inner x y := (inner ℂ (ofFF.symm x) (ofFF.symm y)).re
  conj_inner_symm x y := by
    simp only [conj_trivial]
    rw [← inner_conj_symm, Complex.conj_re]
  re_inner_nonneg x := by
    have := inner_self_nonneg (𝕜 := ℂ) (x := ofFF.symm x)
    simpa using this
  add_left x y z := by
    show (inner ℂ (ofFF.symm x + ofFF.symm y) (ofFF.symm z)).re = _
    rw [inner_add_left, Complex.add_re]
  smul_left x y r := by
    show (inner ℂ ((r : ℂ) • ofFF.symm x) (ofFF.symm y)).re = _
    rw [inner_smul_left]
    simp
  definite x h := by
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ofFF.symm x)
    simp only [RCLike.re_to_complex] at h2
    change (inner ℂ (ofFF.symm x) (ofFF.symm x)).re = 0 at h
    rw [h2] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

/-- The norm of `H_∞^ℝ`: the norm induced by the inner product `eq:RealInnerProduct`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RealFarFieldSpace F) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RealFarFieldSpace F) _ _ _ instCore

/-- `H_∞^ℝ` is a real inner product space. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (RealFarFieldSpace F) :=
  InnerProductSpace.ofCore instCore.toCore

/-- `eq:RealInnerProduct`: `⟨F₁, F₂⟩_{H_∞^ℝ} = Re ⟨F₁, F₂⟩_{H_∞}`. -/
theorem inner_ofFF (x y : F) : inner ℝ (ofFF x) (ofFF y) = (inner ℂ x y).re := rfl

/-- `eq:RealNorm`: `⟨F, F⟩_{H_∞^ℝ} = ‖F‖²_{H_∞}`, since `⟨F, F⟩_{H_∞}` is real. -/
theorem inner_ofFF_self (x : F) : inner ℝ (ofFF x) (ofFF x) = ‖x‖ ^ 2 := by
  rw [inner_ofFF]
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [RCLike.re_to_complex] using h

/-- By `eq:RealNorm`, the norm of `H_∞^ℝ` is the norm of `H_∞`. -/
theorem norm_ofFF (x : F) : ‖ofFF x‖ = ‖x‖ := by
  have h : ‖ofFF x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_ofFF_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The identity `H_∞ → H_∞^ℝ` as an additive equivalence. -/
def ofFFAddEquiv : F ≃+ RealFarFieldSpace F :=
  { ofFF with map_add' := fun _ _ => rfl }

/-- The identity `H_∞ → H_∞^ℝ` is an isometry. -/
def ofFFIsom : F ≃ᵢ RealFarFieldSpace F :=
  { ofFF with
    isometry_toFun := AddMonoidHomClass.isometry_of_norm (ofFFAddEquiv (F := F)) norm_ofFF }

/-- `H_∞^ℝ` is complete, because `H_∞` is and the distances are the same. -/
theorem completeSpace [CompleteSpace F] : CompleteSpace (RealFarFieldSpace F) :=
  (ofFFIsom (F := F)).symm.completeSpace

instance instCompleteSpace [CompleteSpace F] : CompleteSpace (RealFarFieldSpace F) :=
  completeSpace

end RealFarFieldSpace

/-! ### Transfer of code length, covering number and compactness -/

section Transfer

variable {G G' : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup G']

theorem achievesError_image (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) {ε : ℝ} {C : Set G}
    {ℓ : ℕ} (h : AchievesError ε C ℓ) : AchievesError ε (φ '' C) ℓ := by
  obtain ⟨E, D, hED⟩ := h
  have hmem : ∀ g ∈ φ '' C, φ.symm g ∈ C := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [AddEquiv.symm_apply_apply]
  refine ⟨fun g => E ⟨φ.symm g, hmem g g.2⟩, fun b => φ (D b), fun g => ?_⟩
  calc ‖φ (D (E ⟨φ.symm g, hmem g g.2⟩)) - g‖
      = ‖φ (D (E ⟨φ.symm g, hmem g g.2⟩) - φ.symm g)‖ := by
        rw [map_sub, AddEquiv.apply_symm_apply]
    _ = ‖D (E ⟨φ.symm g, hmem g g.2⟩) - φ.symm g‖ := hφ _
    _ ≤ ε := hED ⟨φ.symm g, hmem g g.2⟩

theorem codeLength_image_le (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (ε : ℝ) (C : Set G) :
    codeLength ε (φ '' C) ≤ codeLength ε C := by
  unfold codeLength
  apply sInf_le_sInf
  rintro _ ⟨ℓ, ⟨h1, h2⟩, rfl⟩
  exact ⟨ℓ, ⟨h1, achievesError_image φ hφ h2⟩, rfl⟩

theorem isCovering_image (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) {ε : ℝ} {C : Set G}
    {s : Finset G} (h : IsCovering ε C s) :
    IsCovering ε (φ '' C) (s.map φ.toEquiv.toEmbedding) := by
  obtain ⟨hsub, hcov⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_map]
    exact Set.image_mono hsub
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    refine ⟨φ c, Finset.mem_map_of_mem _ hc, ?_⟩
    rw [← map_sub, hφ]
    exact hxc

theorem coveringNumber_image_le (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (ε : ℝ) (C : Set G) :
    coveringNumber ε (φ '' C) ≤ coveringNumber ε C := by
  unfold coveringNumber
  apply sInf_le_sInf
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s.map φ.toEquiv.toEmbedding, isCovering_image φ hφ hs, by simp⟩

theorem norm_symm (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (y : G') : ‖φ.symm y‖ = ‖y‖ := by
  rw [← hφ, AddEquiv.apply_symm_apply]

theorem symm_image_image' (φ : G ≃+ G') (C : Set G) : φ.symm '' (φ '' C) = C := by
  ext x
  simp

theorem codeLength_image (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (ε : ℝ) (C : Set G) :
    codeLength ε (φ '' C) = codeLength ε C := by
  refine le_antisymm (codeLength_image_le φ hφ ε C) ?_
  have h := codeLength_image_le φ.symm (norm_symm φ hφ) ε (φ '' C)
  rwa [symm_image_image'] at h

theorem coveringNumber_image (φ : G ≃+ G') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (ε : ℝ) (C : Set G) :
    coveringNumber ε (φ '' C) = coveringNumber ε C := by
  refine le_antisymm (coveringNumber_image_le φ hφ ε C) ?_
  have h := coveringNumber_image_le φ.symm (norm_symm φ hφ) ε (φ '' C)
  rwa [symm_image_image'] at h

end Transfer

namespace RealFarFieldSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Lemma (Real Far-Field Space as a Hilbert Space)**, `lem:RealFarFieldSpace`.
`H_∞^ℝ = RealFarFieldSpace F` carries the real inner product `instInnerProductSpace`, which is
`Re ⟨·, ·⟩_{H_∞}` (`eq:RealInnerProduct`); it is complete (a real Hilbert space), satisfies
`eq:RealNorm`, has the norm of `H_∞`, and the code length, the covering number and compactness
of every set `C ⊆ H_∞` are the same in `H_∞` and `H_∞^ℝ`. -/
theorem realFarFieldSpace [CompleteSpace F] :
    CompleteSpace (RealFarFieldSpace F) ∧
    (∀ x y : F, inner ℝ (ofFF x) (ofFF y) = (inner ℂ x y).re) ∧
    (∀ x : F, inner ℝ (ofFF x) (ofFF x) = ‖x‖ ^ 2) ∧
    (∀ x : F, ‖ofFF x‖ = ‖x‖) ∧
    ∀ (C : Set F) (ε : ℝ), codeLength ε (ofFF '' C) = codeLength ε C ∧
      coveringNumber ε (ofFF '' C) = coveringNumber ε C ∧
      (IsCompact (ofFF '' C) ↔ IsCompact C) := by
  refine ⟨completeSpace, inner_ofFF, inner_ofFF_self, norm_ofFF, fun C ε => ⟨?_, ?_, ?_⟩⟩
  · -- The code length depends only on the elements and the distances.
    exact codeLength_image (ofFFAddEquiv (F := F)) norm_ofFF ε C
  · -- So does the covering number.
    exact coveringNumber_image (ofFFAddEquiv (F := F)) norm_ofFF ε C
  · -- The identity is an isometry, hence a homeomorphism.
    exact (ofFFIsom (F := F)).toHomeomorph.isCompact_image

end RealFarFieldSpace

/-! ### Two real directions for one complex direction (`rem:RealDirections`) -/

namespace RealEllipsoid

open RealFarFieldSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem two_mul_mod (n : ℕ) : 2 * n % 2 = 0 := by omega
theorem two_mul_div (n : ℕ) : 2 * n / 2 = n := by omega
theorem two_mul_add_one_mod (n : ℕ) : (2 * n + 1) % 2 = 1 := by omega
theorem two_mul_add_one_div (n : ℕ) : (2 * n + 1) / 2 = n := by omega

/-- The factor `1` or `i` of the `j`-th real direction (`eq:FFRealCoordinates`). -/
noncomputable def dir (j : ℕ) : ℂ := if j % 2 = 0 then 1 else I

/-- The real directions `eq:FFRealCoordinates`: `e_{2n} = u_n`, `e_{2n+1} = i u_n` (Lean
indices). -/
noncomputable def splitDirs (u : ℕ → F) (j : ℕ) : RealFarFieldSpace F := ofFF (dir j • u (j / 2))

/-- The semi axes `eq:FFRealCoordinates`: `τ_{2n} = τ_{2n+1} = σ_n` (Lean indices). -/
def splitAxes (σ : ℕ → ℝ) (j : ℕ) : ℝ := σ (j / 2)

theorem splitDirs_even (u : ℕ → F) (n : ℕ) : splitDirs u (2 * n) = ofFF (u n) := by
  simp [splitDirs, dir]

theorem splitDirs_odd (u : ℕ → F) (n : ℕ) : splitDirs u (2 * n + 1) = ofFF (I • u n) := by
  simp [splitDirs, dir, two_mul_add_one_mod, two_mul_add_one_div]

/-- `eq:FFRealOrthonormal`: the directions `u_n`, `i u_n` are orthonormal in `H_∞^ℝ`. -/
theorem orthonormal_splitDirs (u : ℕ → F) (hu : Orthonormal ℂ u) :
    Orthonormal ℝ (splitDirs u) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [splitDirs]
  rw [inner_ofFF, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hu (i / 2) (j / 2)]
  by_cases h : i / 2 = j / 2
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have : i = j := by omega
      subst this; simp [dir, hi]
    · have : i ≠ j := by omega
      simp [dir, hi, hj, h, this]
    · have : i ≠ j := by omega
      simp [dir, hi, hj, h, this]
    · have : i = j := by omega
      subst this; simp [dir, hi]
  · have : i ≠ j := by omega
    simp [h, this]

/-- `eq:RealDirections`: `a u + b (i u) = (a + i b) u` for real `a, b`. -/
theorem pair_eq (a b : ℝ) (v : F) :
    a • ofFF v + b • ofFF (I • v) = ofFF (((a : ℂ) + b * I) • v) := by
  rw [ofFF_smul, ofFF_smul, smul_smul, ← ofFF_add, ← add_smul]

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- An orthonormal series with square-summable real coefficients converges. -/
theorem summable_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e) {c : ℕ → ℝ}
    (hc : Summable fun n => c n ^ 2) : Summable fun n => c n • e n := by
  have h := (he.orthogonalFamily.summable_iff_norm_sq_summable c).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hc)
  simpa only [LinearIsometry.toSpanSingleton_apply] using h

theorem injective_two_mul : Function.Injective fun k : ℕ => 2 * k := by
  intro a b h; simp only at h; omega

theorem injective_two_mul_add_one : Function.Injective fun k : ℕ => 2 * k + 1 := by
  intro a b h; simp only at h; omega

/-- Property (i) for a numbering with positive nonincreasing singular values: the ellipsoid
`eq:FarFieldEllipsoid` with complex coefficients, regarded in `H_∞^ℝ`, is the ellipsoid
`eq:ellipsoid` with semi axes `τ_j` along `e_j` of `eq:FFRealCoordinates` (`eq:FFRealSplit`). -/
theorem image_eq_ellipsoid [CompleteSpace F] (u : ℕ → F) (hu : Orthonormal ℂ u) (σ : ℕ → ℝ)
    (hσpos : ∀ n, 0 < σ n) (hσanti : Antitone σ) :
    ofFF '' {f | ∃ x : ℕ → ℂ, Summable (fun n => ‖x n‖ ^ 2) ∧ ∑' n, ‖x n‖ ^ 2 ≤ 1 ∧
        HasSum (fun n => (x n * (σ n : ℂ)) • u n) f} =
      ellipsoid (splitDirs u) (splitAxes σ) := by
  have he := orthonormal_splitDirs u hu
  have heE : Orthonormal ℝ fun k => splitDirs u (2 * k) := he.comp _ injective_two_mul
  have heO : Orthonormal ℝ fun k => splitDirs u (2 * k + 1) :=
    he.comp _ injective_two_mul_add_one
  have hσne : ∀ n, σ n ≠ 0 := fun n => (hσpos n).ne'
  have hcont : Continuous (ofFFAddEquiv (F := F)) := (ofFFIsom (F := F)).continuous
  have hcont' : Continuous (ofFFAddEquiv (F := F)).symm := (ofFFIsom (F := F)).symm.continuous
  ext g
  constructor
  · -- `FF(B_J) ⊆ E`: split every complex coefficient into its real and imaginary part.
    rintro ⟨f, ⟨x, hxs, hx1, hf⟩, rfl⟩
    set α : ℕ → ℝ := fun j =>
      if j % 2 = 0 then (x (j / 2)).re * σ (j / 2) else (x (j / 2)).im * σ (j / 2) with hαdef
    have hα0 : ∀ n, α (2 * n) = (x n).re * σ n := fun n => by
      simp [hαdef]
    have hα1 : ∀ n, α (2 * n + 1) = (x n).im * σ n := fun n => by
      simp [hαdef, two_mul_add_one_mod, two_mul_add_one_div]
    have hre : ∀ n, (x n).re ^ 2 ≤ ‖x n‖ ^ 2 := fun n => by
      rw [norm_sq_eq]; nlinarith [sq_nonneg (x n).im]
    have him : ∀ n, (x n).im ^ 2 ≤ ‖x n‖ ^ 2 := fun n => by
      rw [norm_sq_eq]; nlinarith [sq_nonneg (x n).re]
    have hσsq : ∀ n, σ n ^ 2 ≤ σ 0 ^ 2 := fun n =>
      pow_le_pow_left₀ (hσpos n).le (hσanti (Nat.zero_le n)) 2
    -- the coefficients of the even and of the odd directions are square summable
    have hsE : Summable fun k => α (2 * k) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
        (hxs.mul_left (σ 0 ^ 2))
      rw [hα0, mul_pow]
      calc (x k).re ^ 2 * σ k ^ 2 ≤ ‖x k‖ ^ 2 * σ 0 ^ 2 :=
            mul_le_mul (hre k) (hσsq k) (sq_nonneg _) (sq_nonneg _)
        _ = σ 0 ^ 2 * ‖x k‖ ^ 2 := by ring
    have hsO : Summable fun k => α (2 * k + 1) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
        (hxs.mul_left (σ 0 ^ 2))
      rw [hα1, mul_pow]
      calc (x k).im ^ 2 * σ k ^ 2 ≤ ‖x k‖ ^ 2 * σ 0 ^ 2 :=
            mul_le_mul (him k) (hσsq k) (sq_nonneg _) (sq_nonneg _)
        _ = σ 0 ^ 2 * ‖x k‖ ^ 2 := by ring
    have hSE : Summable fun k => α (2 * k) • splitDirs u (2 * k) :=
      summable_smul_of_orthonormal heE hsE
    have hSO : Summable fun k => α (2 * k + 1) • splitDirs u (2 * k + 1) :=
      summable_smul_of_orthonormal heO hsO
    have hall := HasSum.even_add_odd (f := fun j => α j • splitDirs u j) hSE.hasSum hSO.hasSum
    -- pairing the two real directions of a mode gives back the complex term
    have hpair := hSE.hasSum.add hSO.hasSum
    have hterm : (fun k => α (2 * k) • splitDirs u (2 * k) +
        α (2 * k + 1) • splitDirs u (2 * k + 1)) =
        (ofFFAddEquiv (F := F)) ∘ fun n => (x n * (σ n : ℂ)) • u n := by
      funext k
      have hc : ((((x k).re * σ k : ℝ) : ℂ) + (((x k).im * σ k : ℝ) : ℂ) * I) =
          x k * (σ k : ℂ) := by
        push_cast
        conv_rhs => rw [← Complex.re_add_im (x k)]
        ring
      rw [splitDirs_even, splitDirs_odd, hα0, hα1, pair_eq, hc]
      rfl
    rw [hterm] at hpair
    have hsum_eq := hpair.unique (hf.map (ofFFAddEquiv (F := F)) hcont)
    refine ⟨α, ?_, ?_, ?_⟩
    · rw [← show ofFFAddEquiv f = ofFF f from rfl, ← hsum_eq]
      exact hall
    · -- `eq:FFRealSplit`: `|x_n|² = α_{2n}²/τ_{2n}² + α_{2n+1}²/τ_{2n+1}²`
      have hrE : (fun k => α (2 * k) ^ 2 / splitAxes σ (2 * k) ^ 2) = fun k => (x k).re ^ 2 :=
        funext fun k => by
          rw [hα0, splitAxes, two_mul_div]; field_simp [hσne k]
      have hrO : (fun k => α (2 * k + 1) ^ 2 / splitAxes σ (2 * k + 1) ^ 2) =
          fun k => (x k).im ^ 2 :=
        funext fun k => by
          rw [hα1, splitAxes, two_mul_add_one_div]; field_simp [hσne k]
      have hRE : Summable fun k => (x k).re ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hre hxs
      have hRO : Summable fun k => (x k).im ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) him hxs
      have h := HasSum.even_add_odd (f := fun j => α j ^ 2 / splitAxes σ j ^ 2)
        (by rw [hrE]; exact hRE.hasSum) (by rw [hrO]; exact hRO.hasSum)
      exact h.summable
    · have hrE : (fun k => α (2 * k) ^ 2 / splitAxes σ (2 * k) ^ 2) = fun k => (x k).re ^ 2 :=
        funext fun k => by
          rw [hα0, splitAxes, two_mul_div]; field_simp [hσne k]
      have hrO : (fun k => α (2 * k + 1) ^ 2 / splitAxes σ (2 * k + 1) ^ 2) =
          fun k => (x k).im ^ 2 :=
        funext fun k => by
          rw [hα1, splitAxes, two_mul_add_one_div]; field_simp [hσne k]
      have hRE : Summable fun k => (x k).re ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hre hxs
      have hRO : Summable fun k => (x k).im ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) him hxs
      have h := HasSum.even_add_odd (f := fun j => α j ^ 2 / splitAxes σ j ^ 2)
        (by rw [hrE]; exact hRE.hasSum) (by rw [hrO]; exact hRO.hasSum)
      have h2 := hRE.hasSum.add hRO.hasSum
      have h3 : (fun k => (x k).re ^ 2 + (x k).im ^ 2) = fun k => ‖x k‖ ^ 2 :=
        funext fun k => (norm_sq_eq (x k)).symm
      rw [h3] at h2
      rw [h.tsum_eq, h2.unique hxs.hasSum]
      exact hx1
  · -- `E ⊆ FF(B_J)`: combine the coefficients of the two real directions of every mode.
    rintro ⟨α, hg, hαs, hα1⟩
    refine ⟨ofFF.symm g, ?_, by simp⟩
    set x : ℕ → ℂ := fun n => ((α (2 * n) : ℂ) + α (2 * n + 1) * I) / σ n with hxdef
    have hxσ : ∀ n, x n * (σ n : ℂ) = (α (2 * n) : ℂ) + α (2 * n + 1) * I := fun n => by
      simp only [hxdef]
      exact div_mul_cancel₀ _ (by exact_mod_cast hσne n)
    have hxn : ∀ n, ‖x n‖ ^ 2 = α (2 * n) ^ 2 / splitAxes σ (2 * n) ^ 2 +
        α (2 * n + 1) ^ 2 / splitAxes σ (2 * n + 1) ^ 2 := fun n => by
      simp only [hxdef, splitAxes, two_mul_div, two_mul_add_one_div]
      rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    -- the sums of the even and of the odd terms
    have hrE : Summable fun k => α (2 * k) ^ 2 / splitAxes σ (2 * k) ^ 2 :=
      hαs.comp_injective injective_two_mul
    have hrO : Summable fun k => α (2 * k + 1) ^ 2 / splitAxes σ (2 * k + 1) ^ 2 :=
      hαs.comp_injective injective_two_mul_add_one
    have hr := HasSum.even_add_odd (f := fun j => α j ^ 2 / splitAxes σ j ^ 2)
      hrE.hasSum hrO.hasSum
    have hr2 := hrE.hasSum.add hrO.hasSum
    have hxsum : HasSum (fun n => ‖x n‖ ^ 2) (∑' j, α j ^ 2 / splitAxes σ j ^ 2) := by
      rw [hr.unique hαs.hasSum] at hr2
      convert hr2 using 1
      funext n
      exact hxn n
    refine ⟨x, hxsum.summable, by rw [hxsum.tsum_eq]; exact hα1, ?_⟩
    have hSE : Summable fun k => α (2 * k) • splitDirs u (2 * k) :=
      hg.summable.comp_injective injective_two_mul
    have hSO : Summable fun k => α (2 * k + 1) • splitDirs u (2 * k + 1) :=
      hg.summable.comp_injective injective_two_mul_add_one
    have hall := HasSum.even_add_odd (f := fun j => α j • splitDirs u j) hSE.hasSum hSO.hasSum
    have hpair := hSE.hasSum.add hSO.hasSum
    rw [hall.unique hg] at hpair
    have hmap := hpair.map (ofFFAddEquiv (F := F)).symm hcont'
    have hfun : (fun n => (x n * (σ n : ℂ)) • u n) = (ofFFAddEquiv (F := F)).symm ∘
        fun k => α (2 * k) • splitDirs u (2 * k) + α (2 * k + 1) • splitDirs u (2 * k + 1) := by
      funext n
      simp only [Function.comp_apply]
      rw [splitDirs_even, splitDirs_odd, pair_eq, hxσ]
      rfl
    rw [hfun]
    exact hmap

/-! ### A numbering with nonincreasing singular values -/

/-- A countably infinite type with a function `g` whose sets `{g ≥ g μ}` are finite has a
numbering `ν : ℕ ≃ α` along which `g` is nonincreasing (sorting by `g`, ties broken by an
injection into `ℕ`). -/
theorem exists_antitone_numbering {α : Type*} [Infinite α] (enc : α → ℕ)
    (henc : Function.Injective enc) (g : α → ℝ) (hfin : ∀ μ, {μ' | g μ ≤ g μ'}.Finite) :
    ∃ ν : ℕ ≃ α, Antitone (g ∘ ν) := by
  classical
  let key : α → Lex (ℝ × ℕ) := fun μ => toLex (-g μ, enc μ)
  have hkey : Function.Injective key := by
    intro μ μ' h
    have h2 := congrArg (fun p => (ofLex p).2) h
    exact henc h2
  let P : α → Set α := fun μ => {μ' | key μ' < key μ}
  have hPfin : ∀ μ, (P μ).Finite := fun μ => (hfin μ).subset (by
    intro μ' hμ'
    simp only [P, key, Set.mem_ofPred_eq, Prod.Lex.toLex_lt_toLex] at hμ' ⊢
    rcases hμ' with h | ⟨h, _⟩ <;> linarith)
  let rank : α → ℕ := fun μ => (P μ).ncard
  have hmono : ∀ μ μ', key μ < key μ' → rank μ < rank μ' := by
    intro μ μ' h
    refine Set.ncard_lt_ncard ?_ (hPfin μ')
    refine (Set.ssubset_iff_of_subset (fun x hx => lt_trans hx h)).2 ⟨μ, h, fun h' => lt_irrefl (key μ) h'⟩
  have hinj : Function.Injective rank := by
    intro μ μ' h
    by_contra hne
    rcases lt_trichotomy (key μ) (key μ') with h1 | h1 | h1
    · exact absurd h (hmono _ _ h1).ne
    · exact hne (hkey h1)
    · exact absurd h (hmono _ _ h1).ne'
  have : Infinite (Set.range rank) := (Set.infinite_range_of_injective hinj).to_subtype
  let iso := Nat.Subtype.orderIsoOfNat (Set.range rank)
  refine ⟨iso.toEquiv.trans (Equiv.ofInjective rank hinj).symm, ?_⟩
  intro n m hnm
  show g ((Equiv.ofInjective rank hinj).symm (iso m)) ≤ g ((Equiv.ofInjective rank hinj).symm (iso n))
  have ha : rank ((Equiv.ofInjective rank hinj).symm (iso n)) = iso n :=
    Equiv.apply_ofInjective_symm hinj _
  have hb : rank ((Equiv.ofInjective rank hinj).symm (iso m)) = iso m :=
    Equiv.apply_ofInjective_symm hinj _
  have hle : rank ((Equiv.ofInjective rank hinj).symm (iso n)) ≤
      rank ((Equiv.ofInjective rank hinj).symm (iso m)) := by
    rw [ha, hb]; exact_mod_cast iso.monotone hnm
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hk : key ((Equiv.ofInjective rank hinj).symm (iso m)) <
      key ((Equiv.ofInjective rank hinj).symm (iso n)) := by
    simp only [key, Prod.Lex.toLex_lt_toLex]
    left; linarith
  exact absurd hle (not_le.2 (hmono _ _ hk))

/-! ### Modes of a given degree -/

/-- `ModeType ≃ Bool`. -/
def modeTypeEquivBool : ModeType ≃ Bool where
  toFun s := match s with | .TE => true | .TM => false
  invFun b := if b then .TE else .TM
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

theorem modeType_finite : Finite ModeType := Finite.of_equiv Bool modeTypeEquivBool.symm

/-- The modes of degree at most `N` form a finite set. -/
theorem modes_le_finite (N : ℕ) : {μ : Mode | μ.ℓ ≤ N}.Finite := by
  have := modeType_finite
  have hS : ((Set.univ : Set ModeType) ×ˢ (Set.Iic N ×ˢ Set.Icc (-(N : ℤ)) N)).Finite :=
    Set.finite_univ.prod ((Set.finite_Iic N).prod (Set.finite_Icc _ _))
  refine (hS.preimage Mode.toTriple_injective.injOn).subset ?_
  intro μ hμ
  simp only [Set.mem_ofPred_eq] at hμ
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_Iic, Set.mem_Icc, true_and]
  have h1 := μ.neg_le
  have h2 := μ.le
  refine ⟨hμ, ?_, ?_⟩ <;> omega

/-- There are `2(2ℓ+1)` modes of degree `ℓ` (`2ℓ+1` orders for each of the two types). -/
theorem ncard_modes_deg (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    {μ : Mode | μ.ℓ = ℓ}.ncard = 2 * (2 * ℓ + 1) := by
  have hset : (fun μ : Mode => (μ.s, μ.ℓ, μ.m)) '' {μ | μ.ℓ = ℓ} =
      (Set.univ : Set ModeType) ×ˢ ({ℓ} ×ˢ Set.Icc (-(ℓ : ℤ)) ℓ) := by
    ext ⟨s, l, m⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
      Set.mem_Icc, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨μ, hμ, rfl, rfl, rfl⟩
      exact ⟨hμ, hμ ▸ μ.neg_le, hμ ▸ μ.le⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨s, l, m, hℓ, h1, h2⟩, rfl, rfl, rfl, rfl⟩
  rw [← Set.ncard_image_of_injective _ Mode.toTriple_injective, hset, Set.ncard_prod,
    Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ, Nat.card_congr modeTypeEquivBool,
    Nat.card_eq_fintype_card, Fintype.card_bool, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- The type of every mode: its singular value is `σ^TE_ℓ` or `σ^TM_ℓ` with its degree `ℓ`. -/
theorem sel_eq_or (σTE σTM : ℕ → ℝ) (μ : Mode) :
    Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ = σTE μ.ℓ ∨
      Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ = σTM μ.ℓ := by
  obtain ⟨s, ℓ, m, _, _, _⟩ := μ
  cases s
  · left; rfl
  · right; rfl

/-- The set `{x : ℕ+ → ℂ, …}` of `eq:FarFieldEllipsoid` written with the index set `ℕ`. -/
theorem pnat_set_eq (σ : ℕ+ → ℝ) (u : ℕ+ → F) :
    {f | ∃ x : ℕ+ → ℂ, Summable (fun n => ‖x n‖ ^ 2) ∧ ∑' n, ‖x n‖ ^ 2 ≤ 1 ∧
        HasSum (fun n => (x n * (σ n : ℂ)) • u n) f} =
      {f | ∃ x : ℕ → ℂ, Summable (fun n => ‖x n‖ ^ 2) ∧ ∑' n, ‖x n‖ ^ 2 ≤ 1 ∧
        HasSum (fun n => (x n * (σ n.succPNat : ℂ)) • u n.succPNat) f} := by
  ext f
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨fun n => x n.succPNat, ?_, ?_, ?_⟩
    · exact (Equiv.pnatEquivNat.symm.summable_iff (f := fun n => ‖x n‖ ^ 2)).2 h1
    · have := Equiv.pnatEquivNat.symm.tsum_eq (fun n => ‖x n‖ ^ 2)
      simp only [Equiv.pnatEquivNat_symm_apply] at this
      rw [this]; exact h2
    · exact (Equiv.pnatEquivNat.symm.hasSum_iff
        (f := fun n => (x n * (σ n : ℂ)) • u n)).2 h3
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨fun n => x n.natPred, ?_, ?_, ?_⟩
    · exact (Equiv.pnatEquivNat.summable_iff (f := fun n => ‖x n‖ ^ 2)).2 h1
    · have := Equiv.pnatEquivNat.tsum_eq (fun n => ‖x n‖ ^ 2)
      simp only [Equiv.pnatEquivNat_apply] at this
      rw [this]; exact h2
    · have := (Equiv.pnatEquivNat.hasSum_iff
        (f := fun n => (x n * (σ n.succPNat : ℂ)) • u n.succPNat)).2 h3
      simpa only [Function.comp_def, Equiv.pnatEquivNat_apply, PNat.succPNat_natPred] using this

end RealEllipsoid

open RealFarFieldSpace RealEllipsoid in
/-- **Lemma (Far Fields as an Ellipsoid with Real Coefficients)**, `lem:FarFieldRealEllipsoid`.
`T : E →L[ℂ] F` is the far-field operator, `FF(B_J) = T '' closedBall 0 1` the set of far fields.
There are an orthonormal sequence `e` in `H_∞^ℝ`, semi axes `τ` with `eq:FFRealSemiAxes` and
degrees `deg j = ℓ_j ≥ 1` such that (i) `FF(B_J)` is the ellipsoid with semi axes `τ_j` along
`e_j`, (ii) `τ_j ∈ {σ^TE_{ℓ_j}, σ^TM_{ℓ_j}}` and (iii) `#{j : ℓ_j = ℓ} = 4(2ℓ+1)`.
The hypotheses are listed in the file header. -/
theorem farFieldRealEllipsoid
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    -- the spherical Bessel functions and the hypotheses of `ffSingularValuesGeometric`
    (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    -- Olver et al. (10.47.3)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(Real.pi / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    -- Olver et al. (10.14.4)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    -- `eq:xf_derivative` (`lem:BesselRecurrence`)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k Z : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z)
    (normM normN σTE σTM : ℕ → ℝ)
    -- `lem:MultipoleNorms` (`eq:norm_M_reg`, `eq:norm_N_reg`)
    (hM : ∀ ℓ : ℕ, 1 ≤ ℓ → normM ℓ ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hN : ∀ ℓ : ℕ, 1 ≤ ℓ → normN ℓ ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    -- `thm:FFSingularValues` (`eq:FF_sv_TE`, `eq:FF_sv_TM`)
    (hσTE : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ = k * √Z * normM ℓ)
    (hσTM : ∀ ℓ : ℕ, 1 ≤ ℓ → σTM ℓ = k * √Z * normN ℓ)
    -- `thm:FFSingularValues`: the singular values are positive
    (hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σTE ℓ ∧ 0 < σTM ℓ)
    (T : E →L[ℂ] F) (vTE vTM : ℕ → ℤ → E) (Φ Ψ : ℕ → ℤ → F)
    -- `thm:FFSingularValues`, `eq:FF_svd`
    (hTE : ∀ ℓ : ℕ, ∀ m : ℤ, 1 ≤ ℓ → -(ℓ : ℤ) ≤ m → m ≤ ℓ →
      T (vTE ℓ m) = (σTE ℓ : ℂ) • Φ ℓ m)
    (hTM : ∀ ℓ : ℕ, ∀ m : ℤ, 1 ≤ ℓ → -(ℓ : ℤ) ≤ m → m ≤ ℓ →
      T (vTM ℓ m) = (σTM ℓ : ℂ) • Ψ ℓ m)
    -- `thm:FFSingularValues`: the right singular vectors are orthonormal
    (hv : Orthonormal ℂ (Mode.sel vTE vTM))
    -- `lem:vsh_orthonormal`: the left singular vectors form an orthonormal basis
    (hu : ∃ b : HilbertBasis Mode ℂ F, ⇑b = Mode.sel Φ Ψ)
    -- `cor:FarFieldEllipsoid` (`eq:FarFieldEllipsoid`) for every numbering of the modes
    (hFF : ∀ ν : ℕ+ ≃ Mode, T '' Metric.closedBall 0 1 =
      {f | ∃ x : ℕ+ → ℂ, Summable (fun n => ‖x n‖ ^ 2) ∧ ∑' n, ‖x n‖ ^ 2 ≤ 1 ∧
        HasSum (fun n => (x n *
          ((Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) (ν n) : ℝ) : ℂ)) •
            Mode.sel Φ Ψ (ν n)) f}) :
    ∃ (e : ℕ → RealFarFieldSpace F) (τ : ℕ → ℝ) (deg : ℕ → ℕ), Orthonormal ℝ e ∧
      IsSemiAxes τ ∧ ofFF '' (T '' Metric.closedBall 0 1) = ellipsoid e τ ∧
      (∀ i, 1 ≤ deg i ∧ (τ i = σTE (deg i) ∨ τ i = σTM (deg i))) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → Set.ncard {i | deg i = ℓ} = 4 * (2 * ℓ + 1) := by
  classical
  -- `eq:FFSVGeometric` with `q = 1/2` (`cor:FFSingularValuesGeometric`)
  obtain ⟨C, hC, hgeom⟩ := (ffSingularValuesGeometric j J hjJ hJ hrec ha hk hZ
    (q := 1 / 2) (by norm_num) (by norm_num) normM normN σTE σTM hM hN hσTE hσTM).1
  set g : Mode → ℝ := Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) with hgdef
  have hgpos : ∀ μ, 0 < g μ := by
    intro μ
    rcases sel_eq_or σTE σTM μ with h | h <;> rw [hgdef, h]
    · exact (hpos _ μ.one_le).1
    · exact (hpos _ μ.one_le).2
  have hgle : ∀ μ : Mode, g μ ≤ C * (1 / 2) ^ μ.ℓ := by
    intro μ
    rcases sel_eq_or σTE σTM μ with h | h <;> rw [hgdef, h]
    · exact (hgeom _ μ.one_le).1
    · exact (hgeom _ μ.one_le).2
  -- Only finitely many modes have a singular value `≥ δ` for `δ > 0`.
  have hfinδ : ∀ δ : ℝ, 0 < δ → {μ | δ ≤ g μ}.Finite := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hC) (by norm_num : (1 / 2 : ℝ) < 1)
    refine (modes_le_finite N).subset ?_
    intro μ hμ
    simp only [Set.mem_ofPred_eq] at hμ ⊢
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have h1 : ((1 : ℝ) / 2) ^ μ.ℓ ≤ (1 / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
    have h2 : C * (1 / 2) ^ μ.ℓ < δ := by
      calc C * (1 / 2) ^ μ.ℓ ≤ C * (1 / 2) ^ N := by gcongr
        _ < C * (δ / C) := by gcongr
        _ = δ := by field_simp
    linarith [hgle μ]
  -- Step "Construction": a numbering with nonincreasing singular values.
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Mode
  obtain ⟨ν0, hanti⟩ := exists_antitone_numbering enc henc g (fun μ => hfinδ _ (hgpos μ))
  set ν : ℕ+ ≃ Mode := Equiv.pnatEquivNat.trans ν0 with hνdef
  have hνsucc : ∀ n : ℕ, ν n.succPNat = ν0 n := fun n => by
    simp [hνdef, Equiv.pnatEquivNat_apply]
  set σ : ℕ → ℝ := fun n => g (ν0 n) with hσdef
  set u : ℕ → F := fun n => Mode.sel Φ Ψ (ν0 n) with hudef
  have hσpos : ∀ n, 0 < σ n := fun n => hgpos _
  have hσanti : Antitone σ := hanti
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => lt_trans hb (hσpos n),
      fun b hb => ?_⟩
    have hfin : (ν0 ⁻¹' {μ | b ≤ g μ}).Finite :=
      (hfinδ b hb).preimage ν0.injective.injOn
    have := hfin.eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with n hn
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hn
    exact hn
  -- `lem:FarFieldSingleIndex`: the left singular vectors are orthonormal.
  obtain ⟨-, -, b, hb⟩ := farFieldSingleIndex T σTE σTM vTE vTM Φ Ψ hTE hTM hv hu ν
  have huON : Orthonormal ℂ u := by
    have h1 : Orthonormal ℂ fun n : ℕ+ => Mode.sel Φ Ψ (ν n) := hb ▸ b.orthonormal
    have h2 := h1.comp Nat.succPNat Nat.succPNat_injective
    convert h2 using 1
    funext n
    simp only [Function.comp_apply, hνsucc, hudef]
  -- `cor:FarFieldEllipsoid` for this numbering, written with the index set `ℕ`.
  have hK : T '' Metric.closedBall 0 1 =
      {f | ∃ x : ℕ → ℂ, Summable (fun n => ‖x n‖ ^ 2) ∧ ∑' n, ‖x n‖ ^ 2 ≤ 1 ∧
        HasSum (fun n => (x n * (σ n : ℂ)) • u n) f} := by
    rw [hFF ν, pnat_set_eq]
    simp only [hνsucc, hσdef, hudef, hgdef]
  refine ⟨splitDirs u, splitAxes σ, fun i => (ν0 (i / 2)).ℓ, orthonormal_splitDirs u huON,
    ⟨fun i i' hii' => hσanti (Nat.div_le_div_right hii'), fun i => hσpos _,
      hσlim.comp (tendsto_atTop_atTop.2 fun c => ⟨2 * c, fun i hi => by omega⟩)⟩,
    ?_, fun i => ⟨(ν0 (i / 2)).one_le, sel_eq_or σTE σTM _⟩, fun ℓ hℓ => ?_⟩
  · -- Property (i).
    rw [hK]
    exact image_eq_ellipsoid u huON σ hσpos hσanti
  · -- Property (iii): two real directions for each of the `2(2ℓ+1)` modes of degree `ℓ`.
    have hset : {i | (ν0 (i / 2)).ℓ = ℓ} =
        (fun p : ℕ × Fin 2 => 2 * p.1 + (p.2 : ℕ)) ''
          ({n | (ν0 n).ℓ = ℓ} ×ˢ (Set.univ : Set (Fin 2))) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        Prod.exists]
      constructor
      · intro h
        refine ⟨i / 2, ⟨i % 2, Nat.mod_lt _ two_pos⟩, h, ?_⟩
        show 2 * (i / 2) + i % 2 = i
        omega
      · rintro ⟨n, c, hn, rfl⟩
        have hc := c.isLt
        have : (2 * n + (c : ℕ)) / 2 = n := by omega
        rw [this]; exact hn
    have hinj : Function.Injective fun p : ℕ × Fin 2 => 2 * p.1 + (p.2 : ℕ) := by
      rintro ⟨n, c⟩ ⟨n', c'⟩ h
      have hc := c.isLt
      have hc' := c'.isLt
      simp only at h
      have h1 : n = n' := by omega
      have h2 : (c : ℕ) = c' := by omega
      rw [h1, Fin.ext h2]
    have hpre : {n | (ν0 n).ℓ = ℓ} = ν0 ⁻¹' {μ | μ.ℓ = ℓ} := rfl
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_prod, hpre,
      Set.ncard_preimage_of_injective_subset_range ν0.injective (by simp),
      ncard_modes_deg ℓ hℓ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    ring

end Thesis
