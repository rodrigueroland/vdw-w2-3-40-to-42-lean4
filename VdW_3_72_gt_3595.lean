/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 72) > 3595` (`w(2; 3, 72) >= 3596`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_72_3595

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

def red : Nat := 0x2000000000000000040000080000004000010000001100000000000008040000400020000000000000000040000100000080000000800600800000000000000100000001040008000000000120000408010000100022000010000000000000800000000010000000000808000000000020048040000000002804000010008200000000000040410080000800000000008000200000008100000840000000000801000400000040000000000000080001000800201402000000400000008000000000000004000000000000220000011024000000000000081000000000004020000000000002000002000100000008000000090400008000200020000000100000000100000000000c20000040000000000c0000000000080010000000000000018080020000000100000000000000400004208100800000000100428001801000000001000000002000080000000401020020000000000003000002084000000000000010000011000000008000000000800000180000000000221040000000000000204000440000002008000000c000000000000001000000000800a00000000010000000000000000024000000000040000000000002000000100000000000

def blue : Nat := (2 ^ 3595 - 1) ^^^ red

theorem no_red_3ap : clear 3595 3 red = true := by
  decide +kernel

theorem no_blue_72ap : clear 3595 72 blue = true := by
  decide +kernel

theorem vdw_w2_3_72_gt_3595_cert :
    clear 3595 3 red = true ∧ clear 3595 72 blue = true :=
  ⟨no_red_3ap, no_blue_72ap⟩

end VdWCert_72_3595
