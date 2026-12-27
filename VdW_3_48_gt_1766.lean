/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 48) > 1766` (`w(2; 3, 48) >= 1767`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_48_1766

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

def red : Nat := 0x140100000000010040002100800040800000000010000000002840000040000000200100000080110004040002000040000000024000800008004000001880400080044000050000080001200000000c002000002001000002000000020a00040000000a000000800000100000080000001000400008040000000120010004008000002040001040004002028403000000200000812010000000082000004000000001002000000800440000100000000004008000142200002000000000004080000000c1000006000000000008010000100800000000020000000000

def blue : Nat := (2 ^ 1766 - 1) ^^^ red

theorem no_red_3ap : clear 1766 3 red = true := by
  decide +kernel

theorem no_blue_48ap : clear 1766 48 blue = true := by
  decide +kernel

theorem vdw_w2_3_48_gt_1766_cert :
    clear 1766 3 red = true ∧ clear 1766 48 blue = true :=
  ⟨no_red_3ap, no_blue_48ap⟩

end VdWCert_48_1766
