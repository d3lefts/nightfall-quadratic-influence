module

public import ActualSourceQ223802Terminal
public import InfinitePiQ2NativeSupportedTerminal
public import InfinitePiQ2HoeffdingDegree

@[expose] public section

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
         ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by
  exact Nightfall.Observability.ActualSourceQ223802Terminal.actual_source_q2_23802_unconditional
    p hp hp1 f hdegree B hB hf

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
      ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by
  exact Nightfall.InfinitePiQ2NativeSupportedTerminal.native_heterogeneous_q2_105416_supported_unconditional
    A p hp hp1 f hf B hB hbound M hM hI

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
      ((2*(1+Real.sqrt 2))*Real.sqrt 3+11901/6250)^2*B^2*M := by
  exact Nightfall.InfinitePiQ2HoeffdingDegree.infinitePi_q2_105416_hoeffding
    μ G B hB hb hdeg M hM hI

end Nightfall.Palomar.QuadraticInfluence

#print axioms Nightfall.Palomar.QuadraticInfluence.commonFinite
#print axioms Nightfall.Palomar.QuadraticInfluence.nativeFiniteSupported
#print axioms Nightfall.Palomar.QuadraticInfluence.generalProduct
