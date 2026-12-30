module

public import Mathlib
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! Three source-exact endpoints from Quadratic Influence Beyond the Boolean Cube.
All definitions here are original-source concrete definitions; only the three
terminal theorem proofs are intentionally omitted for Comparator. -/

namespace Nightfall.Observability.ActualProductMergeTower
open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α]


noncomputable def originalMass
    (p : ι → α → ℝ) (x : ι → α) : ℝ :=
  ∏ i : ι, p i (x i)

end Nightfall.Observability.ActualProductMergeTower

namespace Nightfall.Observability.ActualSourceANOVA
open Finset
open Nightfall.Observability.ActualProductMergeTower
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]


def merge (U : Finset ι) (x y : ι → α) : ι → α := fun i => if i ∈ U then x i else y i

noncomputable def condExp (p : ι → α → ℝ) (U : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ y, originalMass p y * f (merge U x y)

noncomputable def esComp (p : ι → α → ℝ) (S : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) * condExp p U f x

def ESDegreeLE (p : ι → α → ℝ) (f : (ι → α) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset ι, d < S.card → ∀ x, esComp p S f x = 0

end Nightfall.Observability.ActualSourceANOVA

namespace Nightfall.Observability.ActualSourceVarianceEnergy
open Finset
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualProductMergeTower
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α]


noncomputable def sourceMean (p : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ x : ι → α, originalMass p x * f x

noncomputable def sourceVariance (p : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ x : ι → α, originalMass p x * (f x - sourceMean p f)^2

end Nightfall.Observability.ActualSourceVarianceEnergy

namespace Nightfall.Observability.ActualSourceInfluenceEnergy
open Finset
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualSourceVarianceEnergy
open Nightfall.Observability.ActualProductMergeTower
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α]


noncomputable def sourceInfluence
    (p : ι → α → ℝ) (f : (ι → α) → ℝ) (i : ι) : ℝ :=
  ∑ x : ι → α, originalMass p x *
    (f x - ∑ b : α, p i b * f (Function.update x i b))^2

end Nightfall.Observability.ActualSourceInfluenceEnergy

namespace Nightfall.InfinitePiQ2DegreeRetraction


universe u v w
variable {ι : Type u} [DecidableEq ι]
variable {A : ι → Type v} {B : ι → Type w}


noncomputable def delta
    (i : ι) (a b : A i) (f : ((j : ι) → A j) → ℝ)
    (x : (j : ι) → A j) : ℝ :=
  f (Function.update x i a) - f (Function.update x i b)

end Nightfall.InfinitePiQ2DegreeRetraction

namespace Nightfall.InfinitePiQ2NativeHeterogeneousTerminal
open Finset
open Nightfall.InfinitePiQ2DegreeRetraction
open Nightfall.Observability.ActualProductMergeTower
open Nightfall.Observability.ActualSourceVarianceEnergy
open Nightfall.Observability.ActualSourceInfluenceEnergy
open Nightfall.Observability.ActualSourceANOVA
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]


noncomputable def nativeMass (p : (i : ι) → A i → ℝ)
    (x : (i : ι) → A i) : ℝ := ∏ i : ι, p i (x i)

noncomputable def nativeMean (p : (i : ι) → A i → ℝ)
    (f : ((i : ι) → A i) → ℝ) : ℝ :=
  ∑ x, nativeMass A p x * f x

noncomputable def nativeVariance (p : (i : ι) → A i → ℝ)
    (f : ((i : ι) → A i) → ℝ) : ℝ :=
  ∑ x, nativeMass A p x * (f x - nativeMean A p f)^2

noncomputable def nativeInfluence (p : (i : ι) → A i → ℝ)
    (f : ((i : ι) → A i) → ℝ) (i : ι) : ℝ :=
  ∑ x, nativeMass A p x *
    (f x - ∑ a : A i, p i a * f (Function.update x i a))^2

end Nightfall.InfinitePiQ2NativeHeterogeneousTerminal

namespace Nightfall.InfinitePiQ2NativeSupportedTerminal
open Finset
open Nightfall.InfinitePiQ2DegreeRetraction
open Nightfall.InfinitePiQ2NativeHeterogeneousTerminal
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualSourceInfluenceEnergy
open Nightfall.Observability.ActualSourceVarianceEnergy
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]


def NativeSupported (p : (i : ι) → A i → ℝ)
    (x : (i : ι) → A i) : Prop :=
  ∀ i, 0 < p i (x i)

def NativeSupportedDegreeTwo
    (p : (i : ι) → A i → ℝ)
    (f : ((i : ι) → A i) → ℝ) : Prop :=
  ∀ (i j k : ι) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k)
    (a a' : A i) (b b' : A j) (c c' : A k)
    (x : (m : ι) → A m),
    NativeSupported A p x →
    0 < p i a → 0 < p i a' →
    0 < p j b → 0 < p j b' →
    0 < p k c → 0 < p k c' →
    delta i a a' (delta j b b' (delta k c c' f)) x = 0



end Nightfall.InfinitePiQ2NativeSupportedTerminal

namespace Nightfall.InfinitePiQ2Density
open MeasureTheory

universe u v
variable {ι : Type u} {X : ι → Type v}
variable [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i))
variable [∀ i, IsProbabilityMeasure (μ i)]


noncomputable def sourceL2Variance
    (f : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) : ℝ :=
  ‖f‖ ^ 2 - (∫ x, f x ∂ Measure.infinitePi μ) ^ 2

end Nightfall.InfinitePiQ2Density

namespace Nightfall.InfinitePiQ2InfluenceStability
open MeasureTheory

universe u v
variable {ι : Type u} {X : ι → Type v}
variable [∀ i, MeasurableSpace (X i)]
variable (μ : (i : ι) → Measure (X i))
variable [∀ i, IsProbabilityMeasure (μ i)]


def sourceOtherIndices (i : ι) : Set ι := {j | j ≠ i}

def sourceOtherSigma (i : ι) :
    MeasurableSpace ((j : ι) → X j) :=
  MeasurableSpace.comap
    (fun x : (j : ι) → X j => (sourceOtherIndices i).restrict x)
    (inferInstance : MeasurableSpace ((j : sourceOtherIndices i) → X j))

theorem sourceOtherSigma_le (i : ι) :
    sourceOtherSigma (X := X) i ≤
      (inferInstance : MeasurableSpace ((j : ι) → X j)) := by
  exact (Set.measurable_restrict (sourceOtherIndices i)).comap_le

noncomputable def sourceOtherProjection (i : ι)
    (f : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) :
    Lp ℝ (2 : ENNReal) (Measure.infinitePi μ) :=
  (condExpL2 ℝ ℝ (sourceOtherSigma_le (X := X) i) f :
    Lp ℝ (2 : ENNReal) (Measure.infinitePi μ))

noncomputable def sourceCoordinateResidual (i : ι)
    (f : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) :
    Lp ℝ (2 : ENNReal) (Measure.infinitePi μ) :=
  f - sourceOtherProjection μ i f

noncomputable def sourceCoordinateInfluence (i : ι)
    (f : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) : ℝ :=
  ‖sourceCoordinateResidual μ i f‖ ^ 2

end Nightfall.InfinitePiQ2InfluenceStability

namespace Nightfall.InfinitePiQ2HoeffdingDegree
open MeasureTheory ProbabilityTheory
open Nightfall.InfinitePiQ2InfluenceStability
open Nightfall.InfinitePiQ2Density
universe u v
variable {ι : Type u} [DecidableEq ι] {X : ι → Type v}
variable [∀ i, MeasurableSpace (X i)]


def coordSigma (S : Finset ι) : MeasurableSpace ((i : ι) → X i) :=
  MeasurableSpace.comap (fun x : (i : ι) → X i => fun j : S => x j)
    (inferInstance : MeasurableSpace ((j : S) → X j))

variable (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

def HoeffdingComponent (S : Finset ι)
    (H : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) : Prop :=
  AEStronglyMeasurable[coordSigma (X := X) S] (H : ((i : ι) → X i) → ℝ)
      (Measure.infinitePi μ) ∧
    ∀ i ∈ S, sourceOtherProjection μ i H = 0

def HoeffdingDegreeLeTwo (G : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ)) : Prop :=
  G ∈ (Submodule.span ℝ {H | ∃ S : Finset ι, S.card ≤ 2 ∧
    HoeffdingComponent μ S H}).topologicalClosure



end Nightfall.InfinitePiQ2HoeffdingDegree
namespace Nightfall.Palomar.QuadraticInfluence
open Finset MeasureTheory ProbabilityTheory
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualSourceVarianceEnergy
open Nightfall.Observability.ActualSourceInfluenceEnergy
open Nightfall.InfinitePiQ2NativeSupportedTerminal
open Nightfall.InfinitePiQ2NativeHeterogeneousTerminal
open Nightfall.InfinitePiQ2HoeffdingDegree
open Nightfall.InfinitePiQ2InfluenceStability
open Nightfall.InfinitePiQ2Density

universe u v

/-- The original finite common-alphabet endpoint at the improved coefficient. -/
theorem commonFinite
    {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (p : ι → α → ℝ)
    (hp : ∀ k b, 0 ≤ p k b)
    (hp1 : ∀ k, (∑ b : α, p k b) = 1)
    (f : (ι → α) → ℝ)
    (hdegree : ESDegreeLE p f 2)
    (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M →
       (∀ i, sourceInfluence p f i ≤ M) →
       (sourceVariance p f)^2 ≤
         ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by sorry

/-- Native heterogeneous finite alphabets; degree and bound only on positive source support. -/
theorem nativeFiniteSupported
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (p : (i : ι) → A i → ℝ)
    (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a : A i, p i a = 1)
    (f : ((i : ι) → A i) → ℝ)
    (hf : NativeSupportedDegreeTwo A p f)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x, NativeSupported A p x → |f x| ≤ B)
    (M : ℝ) (hM : 0 ≤ M)
    (hI : ∀ i, nativeInfluence A p f i ≤ M) :
    (nativeVariance A p f)^2 ≤
      ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by sorry

/-- Arbitrary-index, heterogeneous probability product with L²-closed Hoeffding degree at most two. -/
theorem generalProduct
    {ι : Type u} [DecidableEq ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (G : Lp ℝ (2 : ENNReal) (Measure.infinitePi μ))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂ Measure.infinitePi μ, |G x| ≤ B)
    (hdeg : HoeffdingDegreeLeTwo μ G)
    (M : ℝ) (hM : 0 ≤ M)
    (hI : ∀ i : ι, sourceCoordinateInfluence μ i G ≤ M) :
    (sourceL2Variance μ G)^2 ≤
      ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by sorry

end Nightfall.Palomar.QuadraticInfluence
