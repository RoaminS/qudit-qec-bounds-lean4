module
public import Mathlib
@[expose] public section
/- Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0 (Apache-2.0). -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Qudit
abbrev Word (F : Type) (n : ℕ) := Fin n → F × F

variable {F : Type} [Field F] [Fintype F] {n : ℕ}

/-- A nontrivial unitary additive character. The standard choice is
    exp(2πi Tr(x)/p). Its kernel implements trace orthogonality. -/
structure Phase (F : Type) [Field F] where
  χ : AddChar F ℂ
  nontrivial : ∃ z, χ z ≠ 1
  unitary : ∀ z, conj (χ z) = χ (-z)

def sym (a b : F × F) := a.1*b.2 - a.2*b.1
def pairing (a b : Word F n) := ∑ i, sym (a i) (b i)
def zeros (a : Word F n) := univ.filter (fun i => a i = 0)
def pauliWeight (a : Word F n) := ((zeros a)ᶜ).card
def Z (S : Finset (Word F n)) (U : Finset (Fin n)) :=
  S.filter (fun a => U ⊆ zeros a)
def centralizer (P : Phase F) (S : Finset (Word F n)) :=
  univ.filter (fun e => ∀ a ∈ S, P.χ (pairing a e) = 1)

structure Additive (S : Finset (Word F n)) : Prop where
  zero : 0 ∈ S
  sub : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S

structure Code (P : Phase F) (S : Finset (Word F n)) (k d : ℕ)  : Prop extends Additive S where
  size : S.card = (Fintype.card F) ^ (n-k)
  iso : S ⊆ centralizer P S
  dist : ∀ e ∈ centralizer P S, pauliWeight e < d → e ∈ S

def IsQuditStabilizerCode (q n k d : ℕ) : Prop :=
  k ≤ n ∧ ∃ (F : Type) (_f : Field F) (_ft : Fintype F),
    Fintype.card F = q ∧ ∃ (P : Phase F) (S : Finset (Word F n)), Code P S k d

/-- At zero rate the table uses the minimum nonzero stabilizer weight. -/
def TableCode (q n k d : ℕ) : Prop :=
  k ≤ n ∧ ∃ (F : Type) (_f : Field F) (_ft : Fintype F),
    Fintype.card F = q ∧ ∃ (P : Phase F) (S : Finset (Word F n)), Code P S k d ∧
      (k = 0 → ∀ e ∈ S, pauliWeight e < d → e = 0)

def enumerator (S : Finset (Word F n)) (x y : ℂ) :=
  ∑ e ∈ S, x^(n-pauliWeight e) * y^pauliWeight e

def shadow (S : Finset (Word F n)) (σ : Fin n → ℤ) : ℤ :=
  ∑ a ∈ S, ∏ i, ((if a i = 0 then (Fintype.card F : ℤ) else 0) + σ i)

def partialShadow (q n t : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => partialShadow q n t j +
    (↑(n.factorial / (j.factorial * (n-j).factorial)) : ℤ) *
      ((q:ℤ)^j * (-1:ℤ)^(n-j) * ↑((q^2)^(t-j)))

variable {S : Finset (Word F n)}
theorem macWilliams (P : Phase F) (h : Additive S) (x y : ℂ) :
    (S.card : ℂ) * enumerator (centralizer P S) x y =
      enumerator S (x + ((Fintype.card F : ℂ)^2 - 1)*y) (x-y) := sorry

theorem rains (P : Phase F) (h : Additive S) (hi : S ⊆ centralizer P S)
    (σ : Fin n → ℤ) (hs : ∀ i, σ i = 1 ∨ σ i = -1) : 0 ≤ shadow S σ := sorry

theorem parityBound (q n k t : ℕ) (ht : 3 ≤ t) (hn : n = 2*t+k)
    (hq : n+1 = q^2 + t) (ho : ¬ Even (q^2)) : ¬ TableCode q n k (t+1) := sorry

theorem oddMDS (q n k t : ℕ) (hk : 0 < k) (ht : 3 ≤ t) (hn : n = 2*t+k)
    (hq : n+1 = q^2 + t) (ho : ¬ Even (q^2)) : ¬ IsQuditStabilizerCode q n k (t+1) := sorry

theorem monoD {q n k d D : ℕ} (h : IsQuditStabilizerCode q n k D) (hle : d ≤ D) :
    IsQuditStabilizerCode q n k d := sorry

theorem not_code_of_next_n {q n k d : ℕ} (h : ¬ IsQuditStabilizerCode q (n+1) k d) :
    ¬ IsQuditStabilizerCode q n k d := sorry

theorem monoK {q n k K : ℕ} (hq : 1 ≤ q) (hk : k ≤ K) {A C : ℤ} (hc : 0 ≤ C)
    (h : 0 < A - (q : ℤ)^(n-k)*C) : 0 < A - (q : ℤ)^(n-K)*C := sorry

theorem shadowBound (q n k t : ℕ) (hn : n = 2*t+k)
    (neg : partialShadow q n t (n+1) < 0) : ¬ TableCode q n k (t+1) := sorry

theorem shadowPositiveRate (q n k t : ℕ) (hk : 0 < k) (hn : n = 2*t+k)
    (neg : partialShadow q n t (n+1) < 0) : ¬ IsQuditStabilizerCode q n k (t+1) := sorry

theorem cell_3_11_5 : ¬ IsQuditStabilizerCode 3 11 5 4 := sorry

theorem cell_5_27_1 : ¬ IsQuditStabilizerCode 5 27 1 14 := sorry

theorem cell_5_27_21 : ¬ IsQuditStabilizerCode 5 27 21 4 := sorry

theorem cell_5_28_0 : ¬ TableCode 5 28 0 15 := sorry

theorem cell_5_28_20 : ¬ IsQuditStabilizerCode 5 28 20 5 := sorry

theorem cell_5_29_19 : ¬ IsQuditStabilizerCode 5 29 19 6 := sorry

theorem cell_5_30_18 : ¬ IsQuditStabilizerCode 5 30 18 7 := sorry

theorem cell_5_31_1 : ¬ IsQuditStabilizerCode 5 31 1 16 := sorry

theorem cell_5_31_17 : ¬ IsQuditStabilizerCode 5 31 17 8 := sorry

theorem cell_5_32_0 : ¬ TableCode 5 32 0 17 := sorry

theorem cell_5_32_16 : ¬ IsQuditStabilizerCode 5 32 16 9 := sorry

theorem cell_5_33_15 : ¬ IsQuditStabilizerCode 5 33 15 10 := sorry

theorem cell_5_34_14 : ¬ IsQuditStabilizerCode 5 34 14 11 := sorry

theorem cell_5_35_1 : ¬ IsQuditStabilizerCode 5 35 1 18 := sorry

theorem cell_5_35_13 : ¬ IsQuditStabilizerCode 5 35 13 12 := sorry

theorem cell_5_36_0 : ¬ TableCode 5 36 0 19 := sorry

theorem cell_5_36_12 : ¬ IsQuditStabilizerCode 5 36 12 13 := sorry

theorem cell_5_37_11 : ¬ IsQuditStabilizerCode 5 37 11 14 := sorry

theorem cell_5_38_2 : ¬ IsQuditStabilizerCode 5 38 2 19 := sorry

theorem cell_5_38_10 : ¬ IsQuditStabilizerCode 5 38 10 15 := sorry

theorem cell_5_39_1 : ¬ IsQuditStabilizerCode 5 39 1 20 := sorry

theorem cell_5_39_9 : ¬ IsQuditStabilizerCode 5 39 9 16 := sorry

theorem cell_5_40_0 : ¬ TableCode 5 40 0 21 := sorry

theorem cell_5_40_8 : ¬ IsQuditStabilizerCode 5 40 8 17 := sorry

theorem cell_5_41_7 : ¬ IsQuditStabilizerCode 5 41 7 18 := sorry

theorem cell_5_42_2 : ¬ IsQuditStabilizerCode 5 42 2 21 := sorry

theorem cell_5_42_6 : ¬ IsQuditStabilizerCode 5 42 6 19 := sorry

theorem cell_5_43_1 : ¬ IsQuditStabilizerCode 5 43 1 22 := sorry

theorem cell_5_43_5 : ¬ IsQuditStabilizerCode 5 43 5 20 := sorry

theorem cell_5_44_0 : ¬ TableCode 5 44 0 23 := sorry

theorem cell_5_44_4 : ¬ IsQuditStabilizerCode 5 44 4 21 := sorry

theorem cell_5_45_3 : ¬ IsQuditStabilizerCode 5 45 3 22 := sorry

theorem cell_5_46_2 : ¬ IsQuditStabilizerCode 5 46 2 23 := sorry

theorem cell_5_47_1 : ¬ IsQuditStabilizerCode 5 47 1 24 := sorry

theorem cell_5_48_0 : ¬ TableCode 5 48 0 25 := sorry

theorem cell_7_51_45 : ¬ IsQuditStabilizerCode 7 51 45 4 := sorry

theorem cell_7_52_44 : ¬ IsQuditStabilizerCode 7 52 44 5 := sorry

theorem cell_7_53_43 : ¬ IsQuditStabilizerCode 7 53 43 6 := sorry

theorem cell_7_54_42 : ¬ IsQuditStabilizerCode 7 54 42 7 := sorry

theorem cell_7_55_41 : ¬ IsQuditStabilizerCode 7 55 41 8 := sorry

theorem cell_7_56_40 : ¬ IsQuditStabilizerCode 7 56 40 9 := sorry

theorem cell_7_57_39 : ¬ IsQuditStabilizerCode 7 57 39 10 := sorry

theorem cell_7_58_38 : ¬ IsQuditStabilizerCode 7 58 38 11 := sorry

theorem cell_7_59_37 : ¬ IsQuditStabilizerCode 7 59 37 12 := sorry

theorem cell_7_60_36 : ¬ IsQuditStabilizerCode 7 60 36 13 := sorry

theorem cell_7_61_35 : ¬ IsQuditStabilizerCode 7 61 35 14 := sorry

theorem cell_7_62_34 : ¬ IsQuditStabilizerCode 7 62 34 15 := sorry

theorem cell_7_63_33 : ¬ IsQuditStabilizerCode 7 63 33 16 := sorry

theorem cell_7_64_32 : ¬ IsQuditStabilizerCode 7 64 32 17 := sorry

theorem cell_7_65_31 : ¬ IsQuditStabilizerCode 7 65 31 18 := sorry

theorem cell_7_66_30 : ¬ IsQuditStabilizerCode 7 66 30 19 := sorry

theorem cell_7_67_29 : ¬ IsQuditStabilizerCode 7 67 29 20 := sorry

theorem cell_7_68_28 : ¬ IsQuditStabilizerCode 7 68 28 21 := sorry

theorem cell_7_69_27 : ¬ IsQuditStabilizerCode 7 69 27 22 := sorry

theorem cell_7_70_26 : ¬ IsQuditStabilizerCode 7 70 26 23 := sorry

theorem cell_7_71_25 : ¬ IsQuditStabilizerCode 7 71 25 24 := sorry

theorem cell_7_72_24 : ¬ IsQuditStabilizerCode 7 72 24 25 := sorry

theorem cell_7_73_23 : ¬ IsQuditStabilizerCode 7 73 23 26 := sorry

theorem cell_7_74_22 : ¬ IsQuditStabilizerCode 7 74 22 27 := sorry

theorem cell_7_75_21 : ¬ IsQuditStabilizerCode 7 75 21 28 := sorry

theorem cell_7_76_20 : ¬ IsQuditStabilizerCode 7 76 20 29 := sorry

theorem cell_7_77_19 : ¬ IsQuditStabilizerCode 7 77 19 30 := sorry

theorem cell_7_78_18 : ¬ IsQuditStabilizerCode 7 78 18 31 := sorry

theorem cell_7_79_17 : ¬ IsQuditStabilizerCode 7 79 17 32 := sorry

theorem cell_7_80_16 : ¬ IsQuditStabilizerCode 7 80 16 33 := sorry

theorem cell_7_81_15 : ¬ IsQuditStabilizerCode 7 81 15 34 := sorry

theorem cell_7_82_14 : ¬ IsQuditStabilizerCode 7 82 14 35 := sorry

theorem cell_7_83_13 : ¬ IsQuditStabilizerCode 7 83 13 36 := sorry

theorem cell_7_84_12 : ¬ IsQuditStabilizerCode 7 84 12 37 := sorry

theorem cell_7_85_11 : ¬ IsQuditStabilizerCode 7 85 11 38 := sorry

theorem cell_7_86_10 : ¬ IsQuditStabilizerCode 7 86 10 39 := sorry

theorem cell_7_87_9 : ¬ IsQuditStabilizerCode 7 87 9 40 := sorry

theorem cell_7_88_8 : ¬ IsQuditStabilizerCode 7 88 8 41 := sorry

theorem cell_7_89_7 : ¬ IsQuditStabilizerCode 7 89 7 42 := sorry

theorem cell_7_90_6 : ¬ IsQuditStabilizerCode 7 90 6 43 := sorry

theorem cell_7_91_5 : ¬ IsQuditStabilizerCode 7 91 5 44 := sorry

theorem cell_7_92_4 : ¬ IsQuditStabilizerCode 7 92 4 45 := sorry

theorem cell_7_93_3 : ¬ IsQuditStabilizerCode 7 93 3 46 := sorry

theorem cell_7_94_2 : ¬ IsQuditStabilizerCode 7 94 2 47 := sorry

theorem cell_7_95_1 : ¬ IsQuditStabilizerCode 7 95 1 48 := sorry

theorem cell_7_96_0 : ¬ TableCode 7 96 0 49 := sorry

end Qudit

