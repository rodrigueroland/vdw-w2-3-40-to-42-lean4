/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 67) > 3187` (`w(2; 3, 67) >= 3188`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_67_3187

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

def red : Nat := 0x20000000010000000800001000000080001000000000000401000000004420000800000000944000000000008000001000000002010000202080004080000000000000200000400020000000000040040802000000010000000000000800000000821000142008000000000008104200002000000000000008000000050010180000000000000080010000100000130000000000200000410000000000080000000080000004400040000000020900000001000000080004000104200000000000402000000000008300000000000002409800000440000000000002008000000000001000000020000004028040010008000100000000008000200000020000010000000000210000080000000040001000080000014000100020041000000000041000800002014000000000201200402000000000014008000000840000000010000020200000000004400000000800020080080000000001000000400000880020000000040000040000800400100000080000200000000080000000000102000000000080200000000000000

def blue : Nat := (2 ^ 3187 - 1) ^^^ red

theorem no_red_3ap : clear 3187 3 red = true := by
  decide +kernel

theorem no_blue_67ap : clear 3187 67 blue = true := by
  decide +kernel

theorem vdw_w2_3_67_gt_3187_cert :
    clear 3187 3 red = true ∧ clear 3187 67 blue = true :=
  ⟨no_red_3ap, no_blue_67ap⟩

end VdWCert_67_3187
