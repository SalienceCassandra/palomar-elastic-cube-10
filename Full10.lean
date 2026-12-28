module
public import Height10_000
public import Height10_001
public import Height10_002
public import Height10_003
public import Height10_004
public import Height10_011
public import Height10_012
public import Height10_013
public import Height10_014
public import Height10_022
public import Height10_023
public import Height10_024
public import Height10_033
public import Height10_034
public import Height10_044
public import Height10_111
public import Height10_112
public import Height10_113
public import Height10_114
public import Height10_122
public import Height10_123
public import Height10_124
public import Height10_133
public import Height10_134
public import Height10_144
public import Height10_222
public import Height10_223
public import Height10_224
public import Height10_233
public import Height10_234
public import Height10_244
public import Height10_333
public import Height10_334
public import Height10_344
public import Height10_444
public import Planar10

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace ElasticCube
open Bulk
set_option maxHeartbeats 10000000

theorem upper10 : Upper 10 190 := by
  refine upper_from_heights (by decide : 0 < 10) Data10.sound Data10.cover10 ?_
  intro i j k ij jk kn
  have ek : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases ek with rfl | rfl | rfl | rfl | rfl
  · have ej : j = 0 := by omega
    rcases ej with rfl
    · have ei : i = 0 := by omega
      rcases ei with rfl
      · exact Large10_000.certified
  · have ej : j = 0 ∨ j = 1 := by omega
    rcases ej with rfl | rfl
    · have ei : i = 0 := by omega
      rcases ei with rfl
      · exact Large10_001.certified
    · have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · exact Large10_011.certified
      · exact Large10_111.certified
  · have ej : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases ej with rfl | rfl | rfl
    · have ei : i = 0 := by omega
      rcases ei with rfl
      · exact Large10_002.certified
    · have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · exact Large10_012.certified
      · exact Large10_112.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases ei with rfl | rfl | rfl
      · exact Large10_022.certified
      · exact Large10_122.certified
      · exact Large10_222.certified
  · have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases ej with rfl | rfl | rfl | rfl
    · have ei : i = 0 := by omega
      rcases ei with rfl
      · exact Large10_003.certified
    · have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · exact Large10_013.certified
      · exact Large10_113.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases ei with rfl | rfl | rfl
      · exact Large10_023.certified
      · exact Large10_123.certified
      · exact Large10_223.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases ei with rfl | rfl | rfl | rfl
      · exact Large10_033.certified
      · exact Large10_133.certified
      · exact Large10_233.certified
      · exact Large10_333.certified
  · have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ej with rfl | rfl | rfl | rfl | rfl
    · have ei : i = 0 := by omega
      rcases ei with rfl
      · exact Large10_004.certified
    · have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · exact Large10_014.certified
      · exact Large10_114.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases ei with rfl | rfl | rfl
      · exact Large10_024.certified
      · exact Large10_124.certified
      · exact Large10_224.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases ei with rfl | rfl | rfl | rfl
      · exact Large10_034.certified
      · exact Large10_134.certified
      · exact Large10_234.certified
      · exact Large10_334.certified
    · have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases ei with rfl | rfl | rfl | rfl | rfl
      · exact Large10_044.certified
      · exact Large10_144.certified
      · exact Large10_244.certified
      · exact Large10_344.certified
      · exact Large10_444.certified

#print axioms upper10
end ElasticCube
