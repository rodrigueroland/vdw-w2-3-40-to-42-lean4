/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 63) > 2854` (`w(2; 3, 63) >= 2855`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_63_2854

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

def red : Nat := 0x408000002000040000000000100000080000008000000000000001020000000500400002000000800801000048088010000000020008000000000c000000000000022000100040002000000000001000000000000120410000c00000000000240080010068000000000000020000000000000600080100000014001040000000000200200000000002002001800000000004001000000400020010000000000810000000000008820000004200000010000080000000050000208100000040020000000001400100000000800c0000001002800000000004001000000000000448000000000a0010000000001200000000000100004120080000812000040200000400002100000001000000080004000000c0000000200000044000a00020000090000810000000000000200000000240001000000000c0000000000000040001010000000200004080200000000080100000000000004000180000000000

def blue : Nat := (2 ^ 2854 - 1) ^^^ red

theorem no_red_3ap : clear 2854 3 red = true := by
  decide +kernel

theorem no_blue_63ap : clear 2854 63 blue = true := by
  decide +kernel

theorem vdw_w2_3_63_gt_2854_cert :
    clear 2854 3 red = true ∧ clear 2854 63 blue = true :=
  ⟨no_red_3ap, no_blue_63ap⟩

end VdWCert_63_2854
