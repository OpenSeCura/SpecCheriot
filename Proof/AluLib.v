(*
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(* ===========================================================================
 * specAlu computes the same AluOutUnion as wrappedAlu: shared part
 * ===========================================================================
 * Tactics, the class-independent fields and the per-class statements used by
 * AluC1 .. SpecAluC14 (the per-class lemmas, split for parallel builds) and AluEq.
 *
 * Original description:
 * ===========================================================================
 * Main result:
 *   - [specAlu_eq_wrappedAlu]: for every package whose decoder group is well formed
 *     ([SpecWellFormed], Group.v), [specAlu] and [wrappedAlu] return the same value.
 *
 * Method: split the AluOutUnion into its four fields. isComp and dstIdx are equal for any
 * package; the op is equal for any package with a fetch or decode exception. The remaining
 * cases go class by class (AluPre.v, AluC*.v): the tactics evaluate both sides with the functional units kept
 * folded, removes the zero arms of the routing multiplexers (or 0 x = x), rewrites the few
 * shared units that the spec writes out (AdderToOutput), and splits on the remaining boolean
 * inputs. No bit-vector reasoning beyond these identities is needed. *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Bool Lia.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Theorems HelperLemmas.
From Cheriot Require Import SpecDefines FunctionalUnits Alu.
From SpecCheriot Require Import Group Alu.

Import ListNotations.
Local Open Scope guru_scope.

(* ---------------------------------------------------------------------------
 * Evaluation identities
 * --------------------------------------------------------------------------- *)

Lemma spec_or_0_l : forall m (x : Zmod m), Zmod.or Zmod.zero x = x.
Proof. intros m x. unfold Zmod.or. rewrite Zmod.unsigned_0, Z.lor_0_l. apply Zmod.of_Z_unsigned. Qed.

Lemma spec_or_0_r : forall m (x : Zmod m), Zmod.or x Zmod.zero = x.
Proof. intros m x. unfold Zmod.or. rewrite Zmod.unsigned_0, Z.lor_0_r. apply Zmod.of_Z_unsigned. Qed.

Lemma spec_evalOr_bool : forall a b : bool, @evalOrBinary Bool a b = orb a b.
Proof. reflexivity. Qed.

Lemma spec_evalOr_bit : forall n (a b : type (Bit n)), @evalOrBinary (Bit n) a b = Zmod.or a b.
Proof. reflexivity. Qed.

Lemma spec_def_bool : getDefault Bool = false.
Proof. reflexivity. Qed.

Lemma spec_def_bit : forall n, getDefault (Bit n) = Zmod.zero.
Proof. reflexivity. Qed.

Lemma spec_def_fst : forall s k ls, Fst (getDefault (Struct ((s, k) :: ls))) = getDefault k.
Proof. reflexivity. Qed.

Lemma spec_def_snd : forall s k ls, Snd (getDefault (Struct ((s, k) :: ls))) = getDefault (Struct ls).
Proof. reflexivity. Qed.

(* The shared output adder, written out *)
Lemma spec_ato_add : forall a b : type (Bit Xlen),
  evalLetExpr (@AdderToOutput type false a b) = evalExpr (Add [Var type (Bit Xlen) a; Var type (Bit Xlen) b]).
Proof. intros a b. cbn -[Zmod.add]. rewrite Zmod.add_0_r. reflexivity. Qed.

Lemma spec_ato_sub : forall a b : type (Bit Xlen),
  evalLetExpr (@AdderToOutput type true a b) = evalExpr (Sub (Var type (Bit Xlen) a) (Var type (Bit Xlen) b)).
Proof. intros a b. cbn -[Zmod.add Zmod.not]. reflexivity. Qed.

(* CGetBase and CGetTop ignore the length input of the saturater *)
Lemma spec_sat_base : forall b t s,
  evalLetExpr (@Saturater type true false false b t s) = evalLetExpr (@Saturater type true false false b t Zmod.zero).
Proof. reflexivity. Qed.

Lemma spec_sat_top : forall b t s,
  evalLetExpr (@Saturater type false true false b t s) = evalLetExpr (@Saturater type false true false b t Zmod.zero).
Proof. reflexivity. Qed.

(* SealerUnsealer already checks cs2 unsealed, so an extra unsealed conjunct in inBounds is redundant *)
Lemma spec_sealer_unsealed : forall isUnseal inBounds tag ecap cs2,
  evalLetExpr (@SealerUnsealer type isUnseal
    (andb inBounds (negb (negb (Zmod.eqb (Fst (Snd (Snd (Fst (Snd cs2))))) Zmod.zero)))) tag ecap cs2) =
  evalLetExpr (@SealerUnsealer type isUnseal inBounds tag ecap cs2).
Proof.
  intros isUnseal inBounds tag ecap [t2 [[r2 [p2 [ot2 [ce2 [top2 [base2 []]]]]]] [a2 []]]].
  unfold SealerUnsealer. cbn -[Zmod.eqb].
  set (z := @Zmod.eqb (Z.pow 2 CapcOTypeSz) ot2 Zmod.zero).
  change (@Zmod.eqb 8 ot2 (@Zmod.zero 8)) with z.
  destruct z; cbn; rewrite ?Bool.andb_true_r, ?Bool.andb_false_r, ?Bool.andb_false_l; reflexivity.
Qed.

(* MemException checks isSealed before bounds, so an extra unsealed conjunct in inBounds is redundant *)
Lemma spec_memexc_unsealed : forall isStore tag ecap cs1Idx inBounds addr memSize,
  evalLetExpr (@MemException type isStore tag ecap cs1Idx
    (andb inBounds (negb (negb (Zmod.eqb (Fst (Snd (Snd ecap))) Zmod.zero)))) addr memSize) =
  evalLetExpr (@MemException type isStore tag ecap cs1Idx inBounds addr memSize).
Proof.
  intros isStore tag [r [p [ot [ce [top [base []]]]]]] cs1Idx inBounds addr memSize.
  unfold MemException. cbn -[Zmod.eqb].
  set (z := @Zmod.eqb (Z.pow 2 CapcOTypeSz) ot Zmod.zero).
  change (@Zmod.eqb 8 ot (@Zmod.zero 8)) with z.
  destruct z; cbn; rewrite ?Bool.andb_true_r, ?Bool.andb_false_r, ?Bool.andb_false_l; reflexivity.
Qed.

(* Truncating the 33-bit non-wrapping sum of two zero-extended 32-bit addresses equals 32-bit addition *)
Lemma spec_trunc_add_zext : forall (a b : bits AddrSz),
  Zmod.firstn AddrSz
    (Zmod.add (Zmod.add (Zmod.zero : bits (AddrSz + 1)) (Zmod.app a (Zmod.zero : bits 1)))
              (Zmod.app b (Zmod.zero : bits 1))) =
  Zmod.add (Zmod.add Zmod.zero a) b.
Proof.
  intros a b.
  apply Zmod.unsigned_inj.
  rewrite !Zmod.add_0_l, bits.unsigned_firstn, !Zmod.unsigned_add, !bits.unsigned_app by (unfold AddrSz, Xlen; lia).
  rewrite !Zmod.unsigned_0, !Z.shiftl_0_l, !Z.lor_0_r.
  rewrite (Z.mod_small (Zmod.unsigned a + Zmod.unsigned b) (2 ^ (AddrSz + 1))); [reflexivity |].
  pose proof (Zmod.unsigned_range a); pose proof (Zmod.unsigned_range b); unfold AddrSz, Xlen in *; lia.
Qed.

(* Appending a 0-bit zero vector on the low side of a 1-bit value is the identity *)
Lemma spec_app_0_l : forall (x : bits 1),
  Zmod.app (Zmod.zero : bits 0) x = x.
Proof.
  intros x. apply Zmod.unsigned_inj.
  rewrite bits.unsigned_app, Zmod.unsigned_0, Z.shiftl_0_r, Z.lor_0_l by lia.
  reflexivity.
Qed.

(* Concatenating the top AddrSz bits and LSB of an (AddrSz + 1)-bit value recovers it *)
Lemma spec_concat_msb_lsb : forall (s : bits (AddrSz + 1)),
  Zmod.app (Zmod.firstn 1 s) (Zmod_lastn AddrSz s) = s.
Proof.
  intros s. apply Zmod.unsigned_inj, Z.bits_inj_iff. intros i.
  unfold Zmod_lastn.
  rewrite bits.unsigned_app, bits.unsigned_firstn, bits.unsigned_of_Z by (unfold AddrSz, Xlen; lia).
  unfold AddrSz, Xlen in *.
  change (32 + 1 - 32)%Z with 1%Z.
  destruct (Z_lt_ge_dec i 0) as [Hneg|Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity|].
  rewrite Z.lor_spec.
  destruct (Z_lt_ge_dec i 1) as [Hi0|Hi1].
  - rewrite Z.mod_pow2_bits_low, Z.shiftl_spec_low by lia. apply Bool.orb_false_r.
  - rewrite Z.mod_pow2_bits_high, Z.shiftl_spec by lia. cbn [orb].
    destruct (Z_lt_ge_dec (i - 1) 32) as [Hi32|Hi33].
    + rewrite Z.mod_pow2_bits_low, Z.shiftr_spec by lia. f_equal. lia.
    + rewrite Z.mod_pow2_bits_high by lia. symmetry.
      pose proof (Zmod.unsigned_range s) as Hs.
      match goal with |- Z.testbit ?x i = false =>
        rewrite <- (Z.mod_small x (2 ^ 33)) by (change x with (Zmod.unsigned s); lia)
      end.
      apply Z.mod_pow2_bits_high; lia.
Qed.

(* Truncating to 32 bits after clearing bit 0 of a 33-bit value matches clearing bit 0 after truncating *)
Lemma spec_trunc_clear_lsb : forall (s : bits (AddrSz + 1)),
  Zmod.firstn AddrSz (Zmod.app (Zmod.zero : bits 1) (Zmod_lastn AddrSz s)) =
  Zmod.app (Zmod.zero : bits 1) (Zmod_lastn (AddrSz - 1) (Zmod.firstn AddrSz s)).
Proof.
  intros s. apply Zmod.unsigned_inj, Z.bits_inj_iff. intros i.
  unfold Zmod_lastn, AddrSz, Xlen in *.
  change (32 + 1 - 32)%Z with 1%Z; change (32 - (32 - 1))%Z with 1%Z; change (32 - 1)%Z with 31%Z.
  match goal with |- Z.testbit _ i = Z.testbit (@Zmod.unsigned _ ?r) i =>
    change (@Zmod.unsigned (2 ^ 32) r) with (@Zmod.unsigned (2 ^ (1 + 31)) r)
  end.
  rewrite bits.unsigned_firstn, !bits.unsigned_app, !bits.unsigned_of_Z, bits.unsigned_firstn by lia.
  rewrite !Zmod.unsigned_0, !Z.lor_0_l.
  destruct (Z_lt_ge_dec i 0) as [Hneg|Hnn]; [rewrite !Z.testbit_neg_r by lia; reflexivity|].
  destruct (Z_lt_ge_dec i 32) as [Hi32|Hi33].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec i 1) as [Hi0|Hi1].
    + rewrite !Z.shiftl_spec_low by lia. reflexivity.
    + rewrite !Z.shiftl_spec, !Z.mod_pow2_bits_low, !Z.shiftr_spec, Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high, Z.shiftl_spec, Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(* CjalrUnit's ecap and interruptStatus do not depend on inBounds *)
Lemma spec_cjalr_ecap : forall b cs1 inst,
  Fst (Snd (evalLetExpr (@CjalrUnit type b cs1 inst))) =
  Fst (Snd (evalLetExpr (@CjalrUnit type false cs1 inst))).
Proof. reflexivity. Qed.

Lemma spec_cjalr_int : forall b cs1 inst,
  Fst (Snd (Snd (evalLetExpr (@CjalrUnit type b cs1 inst)))) =
  Fst (Snd (Snd (evalLetExpr (@CjalrUnit type false cs1 inst)))).
Proof.
  intros b [t1 [[r1 [p1 [ot1 [ce1 [top1 [base1 []]]]]]] [a1 []]]] inst.
  unfold CjalrUnit. cbn -[Zmod.eqb].
  set (z := @Zmod.eqb (Z.pow 2 CapcOTypeSz) ot1 Zmod.zero).
  change (@Zmod.eqb 8 ot1 (@Zmod.zero 8)) with z.
  destruct z; cbn; rewrite ?Bool.andb_false_r, ?Bool.andb_false_l; reflexivity.
Qed.

(* ---------------------------------------------------------------------------
 * Tactics
 * --------------------------------------------------------------------------- *)

(* Evaluate, keeping the functional units and the bit-vector operations folded *)
Ltac spec_cbn :=
  cbn -[AdderToOutput AdderAccessEnd Shifter AdderBeforeRepCheck SealerUnsealer CjalrUnit Logical
        CAndPerm Bounds BoundsTag Saturater CapSubset CapEq ScrSanitizer EncodeCap DecodeCap
        MemException evalOrBinary getDefault Zmod.or Zmod.add Zmod.firstn Zmod_lastn Zmod.app evalToBit evalFromBit
        Zmod.slu Zmod.sru Zmod.srs Zmod.of_Z].

Ltac spec_norm :=
  repeat progress (try change (@evalOrBinary Bool) with orb;
                   rewrite ?spec_evalOr_bit, ?spec_def_bool, ?spec_def_bit, ?spec_def_fst, ?spec_def_snd,
                           ?Bool.orb_false_l, ?Bool.orb_false_r, ?Bool.andb_false_r, ?Bool.andb_true_r,
                           ?Bool.orb_true_r, ?Bool.andb_true_l, ?Bool.andb_false_l, ?Bool.orb_true_l,
                           ?spec_or_0_l, ?spec_or_0_r, ?evalOrBinary_getDefault_l,
                           ?evalOrBinary_getDefault_r, ?spec_ato_add, ?spec_ato_sub,
                           ?spec_sealer_unsealed, ?spec_memexc_unsealed, ?spec_trunc_add_zext,
                           ?spec_app_0_l, ?spec_concat_msb_lsb, ?spec_trunc_clear_lsb;
                   try match goal with
                       | |- context[Fst (Snd (evalLetExpr (@CjalrUnit type ?b _ _)))] =>
                           match b with false => fail 1 | _ => rewrite (spec_cjalr_ecap b) end
                       | |- context[Fst (Snd (Snd (evalLetExpr (@CjalrUnit type ?b _ _))))] =>
                           match b with false => fail 1 | _ => rewrite (spec_cjalr_int b) end
                       end).

Ltac spec_split :=
  repeat match goal with
         | |- context [if ?b then _ else _] => is_var b; destruct b
         | |- context [@evalFromBit Bool ?e] => destruct (@evalFromBit Bool e)
         end.

Ltac spec_finish :=
  first [ reflexivity
        | match goal with
          | |- context [if ?b then _ else _] =>
              let E := fresh "E" in destruct b eqn:E; try rewrite E; spec_cbn; spec_norm; spec_finish
          end ].


Ltac spec_intro_pkg Hg :=
  match goal with
  | pkg : type AluInInstGroup |- _ =>
      destruct pkg as [wcd [scr [csr [inst [dexc [fexc [cs1 [cs2 [grp []]]]]]]]]];
      cbn -[specGroup] in Hg; subst grp; unfold specGroup
  end.

(* ---------------------------------------------------------------------------
 * Fields that do not depend on the class
 * --------------------------------------------------------------------------- *)

Section Fields.
  Variable pcc : type FullECapWithTag.
  Variable pkg : type AluInInstGroup.

  Local Abbreviation lhs := (evalLetExpr (@wrappedAlu type pcc pkg)).
  Local Abbreviation rhs := (evalLetExpr (@specAlu type pcc pkg)).

  Lemma spec_isComp_eq : lhs.(Fst) = rhs.(Fst).
  Proof. reflexivity. Qed.

  Lemma spec_dstIdx_eq : lhs.(Snd).(Fst) = rhs.(Snd).(Fst).
  Proof. reflexivity. Qed.

  (* A fetch or decode exception decides the op, whatever the instruction *)
  Lemma spec_op_fdExc :
    let fe : type FetchException := evalExpr (##pkg`"fetchExc") in
    let de : type DecodeException := evalExpr (##pkg`"decodeExc") in
    orb (orb (orb (orb (orb fe.(Fst) fe.(Snd).(Fst)) fe.(Snd).(Snd).(Fst)) fe.(Snd).(Snd).(Snd).(Fst))
             de.(Fst)) de.(Snd).(Fst) = true ->
    lhs.(Snd).(Snd).(Snd).(Fst) = rhs.(Snd).(Snd).(Snd).(Fst).
  Proof.
    intros fe de H; subst fe de.
    destruct pkg as [wcd [scr [csr [inst [[ill [asr []]] [[ft [fs [fp [fb []]]]] [cs1 [cs2 [grp []]]]]]]]]].
    cbn in H.
    destruct ft; [reflexivity |]. destruct fs; [reflexivity |]. destruct fp; [reflexivity |].
    destruct fb; [reflexivity |]. destruct ill; [reflexivity |]. destruct asr; [reflexivity |].
    discriminate H.
  Qed.
End Fields.

(* ---------------------------------------------------------------------------
 * Class by class
 * --------------------------------------------------------------------------- *)

(* dstValue, for any fetch or decode exceptions *)
Definition SpecDstEq (c : SpecClass) : Prop :=
  forall (pcc : type FullECapWithTag) (pkg : type AluInInstGroup) isImm isExact isRoundDown isSub,
    evalExpr (##pkg`"instGroup") = specGroup (evalExpr (##pkg`"inst")) c isImm isExact isRoundDown isSub ->
    (evalLetExpr (@wrappedAlu type pcc pkg)).(Snd).(Snd).(Fst) =
    (evalLetExpr (@specAlu type pcc pkg)).(Snd).(Snd).(Fst).

(* The op, without fetch or decode exceptions *)
Definition SpecOpEq (c : SpecClass) : Prop :=
  forall (pcc : type FullECapWithTag) (pkg : type AluInInstGroup) isImm isExact isRoundDown isSub,
    evalExpr (##pkg`"instGroup") = specGroup (evalExpr (##pkg`"inst")) c isImm isExact isRoundDown isSub ->
    let fe : type FetchException := evalExpr (##pkg`"fetchExc") in
    let de : type DecodeException := evalExpr (##pkg`"decodeExc") in
    fe.(Fst) = false -> fe.(Snd).(Fst) = false -> fe.(Snd).(Snd).(Fst) = false ->
    fe.(Snd).(Snd).(Snd).(Fst) = false -> de.(Fst) = false -> de.(Snd).(Fst) = false ->
    (evalLetExpr (@wrappedAlu type pcc pkg)).(Snd).(Snd).(Snd).(Fst) =
    (evalLetExpr (@specAlu type pcc pkg)).(Snd).(Snd).(Snd).(Fst).
