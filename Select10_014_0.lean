module
public import SelectorChunks
public import Wire10_014_0
public import Weights10_014_0

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_014_0
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

open Bulk.Weights10_014_0

theorem complete_mask :
    (((1 <<< block.w)-1) &&& (rejected 10 bad (fixed 10 0 1 4 block) |||
      route moves (DualPack.mono 24 2027))) = (1 <<< block.w)-1 := by
  rw [rejectEq]
  exact missed

theorem forcedAt0 : selectorSlice 0 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt100 : selectorSlice 100 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt200 : selectorSlice 200 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt300 : selectorSlice 300 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt400 : selectorSlice 400 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt500 : selectorSlice 500 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt600 : selectorSlice 600 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt700 : selectorSlice 700 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt800 : selectorSlice 800 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedAt900 : selectorSlice 900 100 (forcedMask 10 0 1 4 X Y Z) forced = true := by decide +kernel
theorem forcedList : selectorRange 0 1000 (forcedMask 10 0 1 4 X Y Z) forced :=
  (selectorJoin (s:=0) (a:=500) (b:=500) (u:=500) (v:=1000) (selectorJoin (s:=0) (a:=200) (b:=300) (u:=200) (v:=500) (selectorJoin (s:=0) (a:=100) (b:=100) (u:=100) (v:=200) (selectorSlice_ok forcedAt0) (selectorSlice_ok forcedAt100) rfl rfl) (selectorJoin (s:=200) (a:=100) (b:=200) (u:=300) (v:=300) (selectorSlice_ok forcedAt200) (selectorJoin (s:=300) (a:=100) (b:=100) (u:=400) (v:=200) (selectorSlice_ok forcedAt300) (selectorSlice_ok forcedAt400) rfl rfl) rfl rfl) rfl rfl) (selectorJoin (s:=500) (a:=200) (b:=300) (u:=700) (v:=500) (selectorJoin (s:=500) (a:=100) (b:=100) (u:=600) (v:=200) (selectorSlice_ok forcedAt500) (selectorSlice_ok forcedAt600) rfl rfl) (selectorJoin (s:=700) (a:=100) (b:=200) (u:=800) (v:=300) (selectorSlice_ok forcedAt700) (selectorJoin (s:=800) (a:=100) (b:=100) (u:=900) (v:=200) (selectorSlice_ok forcedAt800) (selectorSlice_ok forcedAt900) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

theorem freeAt0 : selectorSlice 0 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt100 : selectorSlice 100 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt200 : selectorSlice 200 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt300 : selectorSlice 300 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt400 : selectorSlice 400 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt500 : selectorSlice 500 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt600 : selectorSlice 600 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt700 : selectorSlice 700 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt800 : selectorSlice 800 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeAt900 : selectorSlice 900 100 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free = true := by decide +kernel
theorem freeList : selectorRange 0 1000 (optionalMask 10 0 1 4 (DualPack.mono 24 2027) R (forcedMask 10 0 1 4 X Y Z)) free :=
  (selectorJoin (s:=0) (a:=500) (b:=500) (u:=500) (v:=1000) (selectorJoin (s:=0) (a:=200) (b:=300) (u:=200) (v:=500) (selectorJoin (s:=0) (a:=100) (b:=100) (u:=100) (v:=200) (selectorSlice_ok freeAt0) (selectorSlice_ok freeAt100) rfl rfl) (selectorJoin (s:=200) (a:=100) (b:=200) (u:=300) (v:=300) (selectorSlice_ok freeAt200) (selectorJoin (s:=300) (a:=100) (b:=100) (u:=400) (v:=200) (selectorSlice_ok freeAt300) (selectorSlice_ok freeAt400) rfl rfl) rfl rfl) rfl rfl) (selectorJoin (s:=500) (a:=200) (b:=300) (u:=700) (v:=500) (selectorJoin (s:=500) (a:=100) (b:=100) (u:=600) (v:=200) (selectorSlice_ok freeAt500) (selectorSlice_ok freeAt600) rfl rfl) (selectorJoin (s:=700) (a:=100) (b:=200) (u:=800) (v:=300) (selectorSlice_ok freeAt700) (selectorJoin (s:=800) (a:=100) (b:=100) (u:=900) (v:=200) (selectorSlice_ok freeAt800) (selectorSlice_ok freeAt900) rfl rfl) rfl rfl) rfl rfl) rfl rfl)


theorem selections : selectionsOK 10 0 1 4 (DualPack.mono 24 2027) X Y Z R F U = true :=
  selectorAll forcedList freeList rfl

end Bulk.Large10_014_0
