/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Non-Vacuous Weak `H¹(Q_L)` Half-Boundary Partial-Data 3D Calderón Uniqueness (Bukhgeim–Uhlmann)

Four self-contained Mathlib-only theorems establishing the Bukhgeim–Uhlmann (2002) half-boundary
partial-data 3D Calderón uniqueness theorem directly from non-vacuous Hilbert Sobolev weak `H¹(Q_L)`
front-face Dirichlet-to-Neumann (DtN) pairings on `Q_L = (-L/2, L/2]³` (zero measurements on the
three back faces `Γ_-`, zero globally `C²` Dirichlet solver assumptions):

1. `exists_unique_weakIsoDirichletLift`: unconditional Lax–Milgram weak `H¹(Q_L)` Dirichlet
   solvability for every continuous uniformly elliptic conductivity `0 < c_min ≤ γ ≤ C_max` and
   every trace `G ∈ H¹(Q_L)`.
2. `nonvacuous_partial_data_fourier_cone_zero_3D`: vanishing of the box Fourier transform of
   `q₂ - q₁` on every illuminated cone ball `B((R_c, -R_c, 0), R_c / 2)` directly from front-half
   weak `H¹(Q_L)` DtN equality.
3. `nonvacuous_partial_data_calderon_uniqueness_3D_H1`: global 3D uniqueness `γ₁ = γ₂` directly
   from front-half weak `H¹(Q_L)` DtN equality (zero back-face measurements, zero `C²` solver
   assumption).
4. `nonvacuous_partial_data_calderon_3D_witness`: explicit non-constant smooth conductivity
   witness on `Q_3` satisfying every hypothesis of the partial-data uniqueness theorem together
   with unique weak `H¹(Q_3)` Dirichlet solvability on the corner trace `cornerSqTrace 3`.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace PartialDataCalderon3DChallenge
open MeasureTheory Metric Set Matrix _root_.InnerProductSpace Laplacian
open scoped RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Vanishing on the three unmeasured back faces `Γ_- = ⋃_j {x_j = -L/2}` of `Q_L`. -/
def VanishesBackFaces3D (L : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    φ (boxPoint b3 j (-L / 2) y) = 0

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- `U ∈ L²(Q_L; ℝ⁴)` represents the `H¹(Q_L)` jet `(u, ∇u)` of `u : R3 → ℝ`. -/
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

/-- Hilbert Sobolev space `H¹(Q_L)` defined via distributional integration by parts against all
`C²` test functions vanishing on `∂Q_L`. -/
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the `H¹`-norm closure of `C²` functions vanishing on `∂Q_L`. -/
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

/-- Weak anisotropic energy bilinear form `∫_{Q_L} (∇U)ᵀ A (∇V) dx` on `H¹(Q_L)`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- `U ∈ H¹(Q_L)` is weakly `γ`-harmonic: `∀ E ∈ H¹₀(Q_L), ∫_{Q_L} γ(x) ∇U · ∇E dx = 0`. -/
def IsWeakH1IsoHarmonic (L : ℝ) (γ : R3 → ℝ) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L (isoMat3 γ) U E = 0

/-- **Non-vacuous half-boundary front-face weak `H¹(Q_L)` DtN equality (`Λ_{γ₁}|_{Γ_+} = Λ_{γ₂}|_{Γ_+}`):**
for every `C²` Dirichlet datum `g` and every `C²` test `φ` vanishing on the three unmeasured back
faces `Γ_-`, the weak conormal DtN pairings agree. Zero measurements are taken on `Γ_-`. -/
def HasEqualWeakH1FrontFaceDtN (L : ℝ) (γ₁ γ₂ : R3 → ℝ) : Prop :=
  ∀ (g φ : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
    ∀ (G Φ U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L φ Φ →
      IsWeakH1IsoHarmonic L γ₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L (isoMat3 γ₁) U₁ Φ = h1AnisoBilin L (isoMat3 γ₂) U₂ Φ

/-- Liouville Schrödinger potential `q = Δ(√γ) / √γ` for a real conductivity `γ`. -/
noncomputable def liouvillePotentialReal {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  laplacian (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) x / ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Box Fourier integral `∫_{Q_L} e^{i ⟨ξ, x⟩} f(x) dx`. -/
noncomputable def boxFourier3D (L : ℝ) (f : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * f x

/-- Corner squared-distance trace `x ↦ ‖x - (L/2, L/2, L/2)‖²` on `Q_L`. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

/-- **Unconditional `H¹(Q_L)` Weak Dirichlet Solvability (Non-Vacuity of Weak DtN):**
for every `L > 0` and every continuous uniformly elliptic isotropic conductivity
`0 < c_min ≤ γ(x) ≤ C_max`, every `G ∈ H¹(Q_L)` admits a unique weak `γ`-harmonic Dirichlet lift
`U ∈ G + H¹₀(Q_L)`. -/
theorem exists_unique_weakIsoDirichletLift {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1IsoHarmonic L γ U ∧ U - G ∈ H10Box3 L := by
  sorry

/-- **Bukhgeim–Uhlmann Illuminated-Cone Fourier Vanishing from Front-Half Weak `H¹(Q_L)` DtN:**
equal weak `H¹(Q_L)` conormal DtN pairings tested only against `φ` vanishing on the three back
faces `Γ_-` force `boxFourier3D L (q₂ - q₁) ζ = 0` on every ball `closedBall (R_c, -R_c, 0) (R_c/2)`. -/
theorem nonvacuous_partial_data_fourier_cone_zero_3D
    {X : Set R3} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1FrontFaceDtN L γ₁ γ₂)
    {R_c : ℝ} (hRc : 0 < R_c) {ζ : R3}
    (hζ : ζ ∈ Metric.closedBall (mkR3 R_c (-R_c) 0) (R_c / 2)) :
    boxFourier3D L (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ = 0 := by
  sorry

/-- **Non-Vacuous Bukhgeim–Uhlmann Half-Boundary 3D Calderón Global Uniqueness:**
front-half weak `H¹(Q_L)` DtN equality (zero back-face measurements, zero `C²` Dirichlet solver
assumption) uniquely determines `γ₁ = γ₂` everywhere on `ℝ³`. -/
theorem nonvacuous_partial_data_calderon_uniqueness_3D_H1
    {X : Set R3} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1FrontFaceDtN L γ₁ γ₂) :
    γ₁ = γ₂ := by
  sorry

/-- **Explicit Non-Vacuity Witness (Half-Boundary Weak `H¹` 3D Calderón):**
there exists a non-constant `C²` conductivity `γ` supported in `closedBall 0 1 ⊂ Q_3` (`1 ≤ γ ≤ 2`)
satisfying `HasEqualWeakH1FrontFaceDtN 3 γ γ` and admitting a unique weak `γ`-harmonic `H¹(Q_3)`
Dirichlet solution for the corner trace `cornerSqTrace 3` (which admits no globally `C²` solution). -/
theorem nonvacuous_partial_data_calderon_3D_witness :
    ∃ γ : R3 → ℝ,
      ContDiff ℝ 2 γ ∧
      (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      γ 0 ≠ γ (mkR3 2 0 0) ∧
      HasEqualWeakH1FrontFaceDtN 3 γ γ ∧
      ∃ G : H1Ambient 3, IsH1Jet 3 (cornerSqTrace 3) G ∧
        ∃! U : H1Ambient 3, IsWeakH1IsoHarmonic 3 γ U ∧ U - G ∈ H10Box3 3 := by
  sorry

end PartialDataCalderon3DChallenge
end
