module
public import QuditQEC
@[expose] public section
/- Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0 (Apache-2.0). -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Qudit
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
theorem cell_3_11_5 : ¬ IsQuditStabilizerCode 3 11 5 4 :=
  oddMDS 3 11 5 3 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_27_1 : ¬ IsQuditStabilizerCode 5 27 1 14 :=
  shadowPositiveRate 5 27 1 13 (by decide) rfl (by decide +kernel)

theorem cell_5_27_21 : ¬ IsQuditStabilizerCode 5 27 21 4 :=
  oddMDS 5 27 21 3 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_28_0 : ¬ TableCode 5 28 0 15 :=
  shadowBound 5 28 0 14 rfl (by decide +kernel)

theorem cell_5_28_20 : ¬ IsQuditStabilizerCode 5 28 20 5 :=
  oddMDS 5 28 20 4 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_29_19 : ¬ IsQuditStabilizerCode 5 29 19 6 :=
  oddMDS 5 29 19 5 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_30_18 : ¬ IsQuditStabilizerCode 5 30 18 7 :=
  oddMDS 5 30 18 6 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_31_1 : ¬ IsQuditStabilizerCode 5 31 1 16 :=
  shadowPositiveRate 5 31 1 15 (by decide) rfl (by decide +kernel)

theorem cell_5_31_17 : ¬ IsQuditStabilizerCode 5 31 17 8 :=
  oddMDS 5 31 17 7 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_32_0 : ¬ TableCode 5 32 0 17 :=
  shadowBound 5 32 0 16 rfl (by decide +kernel)

theorem cell_5_32_16 : ¬ IsQuditStabilizerCode 5 32 16 9 :=
  oddMDS 5 32 16 8 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_33_15 : ¬ IsQuditStabilizerCode 5 33 15 10 :=
  oddMDS 5 33 15 9 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_34_14 : ¬ IsQuditStabilizerCode 5 34 14 11 :=
  oddMDS 5 34 14 10 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_35_1 : ¬ IsQuditStabilizerCode 5 35 1 18 :=
  shadowPositiveRate 5 35 1 17 (by decide) rfl (by decide +kernel)

theorem cell_5_35_13 : ¬ IsQuditStabilizerCode 5 35 13 12 :=
  oddMDS 5 35 13 11 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_36_0 : ¬ TableCode 5 36 0 19 :=
  shadowBound 5 36 0 18 rfl (by decide +kernel)

theorem cell_5_36_12 : ¬ IsQuditStabilizerCode 5 36 12 13 :=
  oddMDS 5 36 12 12 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_37_11 : ¬ IsQuditStabilizerCode 5 37 11 14 :=
  oddMDS 5 37 11 13 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_38_2 : ¬ IsQuditStabilizerCode 5 38 2 19 :=
  shadowPositiveRate 5 38 2 18 (by decide) rfl (by decide +kernel)

theorem cell_5_38_10 : ¬ IsQuditStabilizerCode 5 38 10 15 :=
  oddMDS 5 38 10 14 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_39_1 : ¬ IsQuditStabilizerCode 5 39 1 20 :=
  shadowPositiveRate 5 39 1 19 (by decide) rfl (by decide +kernel)

theorem cell_5_39_9 : ¬ IsQuditStabilizerCode 5 39 9 16 :=
  oddMDS 5 39 9 15 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_40_0 : ¬ TableCode 5 40 0 21 :=
  shadowBound 5 40 0 20 rfl (by decide +kernel)

theorem cell_5_40_8 : ¬ IsQuditStabilizerCode 5 40 8 17 :=
  oddMDS 5 40 8 16 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_41_7 : ¬ IsQuditStabilizerCode 5 41 7 18 :=
  oddMDS 5 41 7 17 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_42_2 : ¬ IsQuditStabilizerCode 5 42 2 21 :=
  shadowPositiveRate 5 42 2 20 (by decide) rfl (by decide +kernel)

theorem cell_5_42_6 : ¬ IsQuditStabilizerCode 5 42 6 19 :=
  oddMDS 5 42 6 18 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_43_1 : ¬ IsQuditStabilizerCode 5 43 1 22 :=
  shadowPositiveRate 5 43 1 21 (by decide) rfl (by decide +kernel)

theorem cell_5_43_5 : ¬ IsQuditStabilizerCode 5 43 5 20 :=
  oddMDS 5 43 5 19 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_44_0 : ¬ TableCode 5 44 0 23 :=
  shadowBound 5 44 0 22 rfl (by decide +kernel)

theorem cell_5_44_4 : ¬ IsQuditStabilizerCode 5 44 4 21 :=
  oddMDS 5 44 4 20 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_45_3 : ¬ IsQuditStabilizerCode 5 45 3 22 :=
  oddMDS 5 45 3 21 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_46_2 : ¬ IsQuditStabilizerCode 5 46 2 23 :=
  oddMDS 5 46 2 22 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_47_1 : ¬ IsQuditStabilizerCode 5 47 1 24 :=
  oddMDS 5 47 1 23 (by decide) (by decide) rfl rfl (by decide)

theorem cell_5_48_0 : ¬ TableCode 5 48 0 25 :=
  parityBound 5 48 0 24 (by decide) rfl rfl (by decide)

theorem cell_7_51_45 : ¬ IsQuditStabilizerCode 7 51 45 4 :=
  oddMDS 7 51 45 3 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_52_44 : ¬ IsQuditStabilizerCode 7 52 44 5 :=
  oddMDS 7 52 44 4 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_53_43 : ¬ IsQuditStabilizerCode 7 53 43 6 :=
  oddMDS 7 53 43 5 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_54_42 : ¬ IsQuditStabilizerCode 7 54 42 7 :=
  oddMDS 7 54 42 6 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_55_41 : ¬ IsQuditStabilizerCode 7 55 41 8 :=
  oddMDS 7 55 41 7 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_56_40 : ¬ IsQuditStabilizerCode 7 56 40 9 :=
  oddMDS 7 56 40 8 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_57_39 : ¬ IsQuditStabilizerCode 7 57 39 10 :=
  oddMDS 7 57 39 9 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_58_38 : ¬ IsQuditStabilizerCode 7 58 38 11 :=
  oddMDS 7 58 38 10 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_59_37 : ¬ IsQuditStabilizerCode 7 59 37 12 :=
  oddMDS 7 59 37 11 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_60_36 : ¬ IsQuditStabilizerCode 7 60 36 13 :=
  oddMDS 7 60 36 12 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_61_35 : ¬ IsQuditStabilizerCode 7 61 35 14 :=
  oddMDS 7 61 35 13 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_62_34 : ¬ IsQuditStabilizerCode 7 62 34 15 :=
  oddMDS 7 62 34 14 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_63_33 : ¬ IsQuditStabilizerCode 7 63 33 16 :=
  oddMDS 7 63 33 15 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_64_32 : ¬ IsQuditStabilizerCode 7 64 32 17 :=
  oddMDS 7 64 32 16 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_65_31 : ¬ IsQuditStabilizerCode 7 65 31 18 :=
  oddMDS 7 65 31 17 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_66_30 : ¬ IsQuditStabilizerCode 7 66 30 19 :=
  oddMDS 7 66 30 18 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_67_29 : ¬ IsQuditStabilizerCode 7 67 29 20 :=
  oddMDS 7 67 29 19 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_68_28 : ¬ IsQuditStabilizerCode 7 68 28 21 :=
  oddMDS 7 68 28 20 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_69_27 : ¬ IsQuditStabilizerCode 7 69 27 22 :=
  oddMDS 7 69 27 21 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_70_26 : ¬ IsQuditStabilizerCode 7 70 26 23 :=
  oddMDS 7 70 26 22 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_71_25 : ¬ IsQuditStabilizerCode 7 71 25 24 :=
  oddMDS 7 71 25 23 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_72_24 : ¬ IsQuditStabilizerCode 7 72 24 25 :=
  oddMDS 7 72 24 24 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_73_23 : ¬ IsQuditStabilizerCode 7 73 23 26 :=
  oddMDS 7 73 23 25 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_74_22 : ¬ IsQuditStabilizerCode 7 74 22 27 :=
  oddMDS 7 74 22 26 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_75_21 : ¬ IsQuditStabilizerCode 7 75 21 28 :=
  oddMDS 7 75 21 27 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_76_20 : ¬ IsQuditStabilizerCode 7 76 20 29 :=
  oddMDS 7 76 20 28 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_77_19 : ¬ IsQuditStabilizerCode 7 77 19 30 :=
  oddMDS 7 77 19 29 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_78_18 : ¬ IsQuditStabilizerCode 7 78 18 31 :=
  oddMDS 7 78 18 30 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_79_17 : ¬ IsQuditStabilizerCode 7 79 17 32 :=
  oddMDS 7 79 17 31 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_80_16 : ¬ IsQuditStabilizerCode 7 80 16 33 :=
  oddMDS 7 80 16 32 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_81_15 : ¬ IsQuditStabilizerCode 7 81 15 34 :=
  oddMDS 7 81 15 33 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_82_14 : ¬ IsQuditStabilizerCode 7 82 14 35 :=
  oddMDS 7 82 14 34 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_83_13 : ¬ IsQuditStabilizerCode 7 83 13 36 :=
  oddMDS 7 83 13 35 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_84_12 : ¬ IsQuditStabilizerCode 7 84 12 37 :=
  oddMDS 7 84 12 36 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_85_11 : ¬ IsQuditStabilizerCode 7 85 11 38 :=
  oddMDS 7 85 11 37 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_86_10 : ¬ IsQuditStabilizerCode 7 86 10 39 :=
  oddMDS 7 86 10 38 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_87_9 : ¬ IsQuditStabilizerCode 7 87 9 40 :=
  oddMDS 7 87 9 39 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_88_8 : ¬ IsQuditStabilizerCode 7 88 8 41 :=
  oddMDS 7 88 8 40 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_89_7 : ¬ IsQuditStabilizerCode 7 89 7 42 :=
  oddMDS 7 89 7 41 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_90_6 : ¬ IsQuditStabilizerCode 7 90 6 43 :=
  oddMDS 7 90 6 42 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_91_5 : ¬ IsQuditStabilizerCode 7 91 5 44 :=
  oddMDS 7 91 5 43 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_92_4 : ¬ IsQuditStabilizerCode 7 92 4 45 :=
  oddMDS 7 92 4 44 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_93_3 : ¬ IsQuditStabilizerCode 7 93 3 46 :=
  oddMDS 7 93 3 45 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_94_2 : ¬ IsQuditStabilizerCode 7 94 2 47 :=
  oddMDS 7 94 2 46 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_95_1 : ¬ IsQuditStabilizerCode 7 95 1 48 :=
  oddMDS 7 95 1 47 (by decide) (by decide) rfl rfl (by decide)

theorem cell_7_96_0 : ¬ TableCode 7 96 0 49 :=
  parityBound 7 96 0 48 (by decide) rfl rfl (by decide)

end Qudit

