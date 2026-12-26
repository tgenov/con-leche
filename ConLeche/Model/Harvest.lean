module

public import ConLeche.Model.BasisCons
public import ConLeche.Semantics.DeclRun
import ConLeche.Verify.InferLemmas
import ConLeche.Model.RecRulesCons

public section

/-!
# The harvest on values, value kinds (task NOTERM, L4; port of `Model/Harvest.lean`)

From a checked `def`/`theorem`/`opaque`/`axiom`'s run record (`DeclDefnRun`, `DeclThmRun`,
`DeclOpaqueRun`, `ConstantValRun`) and the claims at the prefix environment, the model grows by
the new constant (`EnvModel.consS`, `Model/BasisCons.lean`):

* **the leaf is the value's value** (`valueLeaf`: `eval` of the stored value at the
  constant's own level values).  The old leaf of a proof, the canonical proof `.prf`, needs
  no case split any more: where the stored type is a truth value (`SemPropType`), the value
  is a member of it, so it IS the point (`valueLeafS_pt`).  A theorem's leaf is the point
  (`fun _ => pt`); an axiom's is the branch's value, or the point where its type is a truth
  value (`axiomLeaf`);
* **the type law** (`ConstTy`) is the claims' sort row of the type run, and the membership is
  the claims' value row carried across the defeq run;
* **the value law** (`Defn`) of a definition is the leaf's definition, its grading the value
  row's (no `LeafReads` disjunction);
* **the laws at the extension**: `basis_pinned`, `nat_heads`, `eq_law`, `reduce_ops`,
  `proj_ok`, `rec_ctors` are transported here (the head is no reserved name and no
  inductive); `nat_ops`, `div_mod`, `rec_rules`, `tower_ok` and the recorded blocks' clauses
  are PREMISES (`OwnedLaws`, `hlfp`): their transports and the operations' own installs
  are their owners' (`Model/NatEqs`, `Model/DivMod`/`DivModCert`, L3's `RecRulesCons`,
  L5's tower and lfp transports).

The claims are hypotheses in the shapes of the RECIPE (§1.5): `HarvestClaims` bundles the
three, stated inline, so that L3's claim definitions discharge it field by field.  The
coverage step (`CoverStepLeaf`) is the assembly's (L6); its leaf fact is the conclusion's
`SemPropType … → M' n vals = pt`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint ρ₀ σ₀
  inferTypeCore isDefEqCore whnf ensureSortCore)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The claims, as hypotheses -/

/-- **The three claims at one level assignment** (RECIPE §1.5's `WhnfClaim`, `DefEqClaim`,
`InferClaim`, stated inline). -/
structure HarvestClaims (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop where
  whnf : ∀ {d : Nat} {e e' : Expr}, whnf .verified false env d e = .ok e' → Frame d e →
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt →
      WellDenoted M φ σ ρ₀ e' ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ e'
  defeq : ∀ {d : Nat} {a b : Expr}, isDefEqCore .verified false env d a b = .ok true →
    Frame d a → Frame d b →
    ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b →
      WellDenoted M φ σ ρ₀ a → WellDenoted M φ σ ρ₀ b →
      eval M φ σ ρ₀ a ≠ pt → eval M φ σ ρ₀ b ≠ pt → eval M φ σ ρ₀ a = eval M φ σ ρ₀ b
  infer : ∀ {d : Nat} {e t : Expr}, inferTypeCore .verified false env d e = .ok t →
    Frame d e → ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t

/-! ## The rows of a closed subject -/

omit [SetTheory V] in
/-- A closed, free-variable-free term is framed at depth `0` and places no leaf. -/
theorem frame0_of_closed {e : Expr} (hf : e.hasFvar = false)
    (hb : e.looseBVarsBounded 0 = true) : Frame 0 e :=
  ⟨Expr.WScoped.of_not_hasFvar hf, hb, fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at hl; exact nomatch hl⟩

theorem fvarsOk_of_nil {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {e : Expr}
    (h : e.fvarLeaves = []) : FvarsOk M φ σ e := fun l hl => by
  rw [h] at hl; exact nomatch hl

/-- An inferred type of a closed subject is closed and leaf-free. -/
theorem infer_closed (hwf : EnvWF env) {e t : Expr}
    (hrun : inferTypeCore .verified false env 0 e = .ok t) (hf : e.hasFvar = false)
    (hb : e.looseBVarsBounded 0 = true) : Frame 0 t ∧ t.fvarLeaves = [] := by
  have hfe := frame0_of_closed hf hb
  have hnil : t.fvarLeaves = [] := by
    cases hh : t.fvarLeaves with
    | nil => rfl
    | cons l ls =>
      have := ConLeche.inferTypeCore_fvarLeaves hwf hrun hfe.1 l (by rw [hh]; exact List.mem_cons_self ..)
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at this
      exact nomatch this
  exact ⟨⟨ConLeche.inferTypeCore_WScoped hwf hrun hfe.1,
    ConLeche.inferTypeCore_looseBVars hwf hrun hfe.1 hfe.2.1 hfe.2.2,
    fun l hl => by rw [hnil] at hl; exact nomatch hl⟩, hnil⟩

/-- **The sort row** (`sortSemAt_of_claims` at the empty context): a closed type whose inferred
type reduces to a sort is graded and lies in that sort's universe. -/
theorem sortRow {M : Name → List Nat → V} {φ : Name → Nat} (hcl : HarvestClaims env M φ)
    (hwf : EnvWF env) {ty stype : Expr} {u : Level}
    (hst : inferTypeCore .verified false env 0 ty = .ok stype)
    (hens : ensureSortCore .verified false env 0 stype = .ok u)
    (hf : ty.hasFvar = false) (hb : ty.looseBVarsBounded 0 = true) :
    WellDenoted M φ σ₀ ρ₀ ty ∧ eval M φ σ₀ ρ₀ ty ∈ˢ (univ (u.eval φ) : V) := by
  have hfe := frame0_of_closed hf hb
  obtain ⟨hwd, hgs, hm⟩ := hcl.infer hst hfe σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hf))
  obtain ⟨hfs, hns⟩ := infer_closed hwf hst hf hb
  have heq := (hcl.whnf (ConLeche.ensureSortCore_inv hens) hfs σ₀ (fvarsOk_of_nil hns) hgs.1
    hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, hm⟩

/-- **The value row**: a closed value whose inferred type is defeq to a graded closed type is
graded and a member of it. -/
theorem valueRow {M : Name → List Nat → V} {φ : Name → Nat} (hcl : HarvestClaims env M φ)
    (hwf : EnvWF env) {value vtype ty : Expr}
    (hvrun : inferTypeCore .verified false env 0 value = .ok vtype)
    (hvde : isDefEqCore .verified false env 0 vtype ty = .ok true)
    (hvf : value.hasFvar = false) (hvb : value.looseBVarsBounded 0 = true)
    (htf : ty.hasFvar = false) (htb : ty.looseBVarsBounded 0 = true)
    (hty : WellDenotedTy M φ σ₀ ρ₀ ty) :
    WellDenoted M φ σ₀ ρ₀ value ∧ eval M φ σ₀ ρ₀ value ∈ˢ eval M φ σ₀ ρ₀ ty := by
  obtain ⟨hwd, hgt, hm⟩ := hcl.infer hvrun (frame0_of_closed hvf hvb) σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hvf))
  obtain ⟨hft, hnt⟩ := infer_closed hwf hvrun hvf hvb
  have heq := hcl.defeq hvde hft (frame0_of_closed htf htb) σ₀ (fvarsOk_of_nil hnt)
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar htf)) hgt.1 hty.1 hgt.2.ne_pt
    hty.2.ne_pt
  exact ⟨hwd, heq ▸ hm⟩

/-! ## The leaves -/

/-- **A stored type that is a truth value at every level values** (`SemPropType`): where a
constant's leaf is the point. -/
@[expose] def SemPropType (M : Name → List Nat → V) (ps : List Name) (ty : Expr) : Prop :=
  ∀ vals : List Nat, vals.length = ps.length →
    eval M (Level.assign ps vals) σ₀ ρ₀ ty ∈ˢ (univZero : V)

/-- **A value kind's leaf**: the stored value's value at the constant's level values. -/
@[expose] noncomputable def valueLeaf (M : Name → List Nat → V) (ps : List Name)
    (value : Expr) : List Nat → V :=
  fun vals => eval M (Level.assign ps vals) σ₀ ρ₀ value

/-- **An axiom's leaf**: the point where its type is a truth value, the branch's value
otherwise. -/
@[expose] noncomputable def axiomLeaf (M : Name → List Nat → V) (ps : List Name) (ty : Expr)
    (A : List Nat → V) : List Nat → V :=
  open Classical in if SemPropType M ps ty then fun _ => pt else A

/-- The value's leaf is the point where the type is a truth value holding it. -/
theorem valueLeafS_pt {M : Name → List Nat → V} {ps : List Name} {value ty : Expr}
    (hmem : ∀ vals : List Nat, vals.length = ps.length →
      valueLeaf M ps value vals ∈ˢ eval M (Level.assign ps vals) σ₀ ρ₀ ty)
    (hp : SemPropType M ps ty) :
    ∀ vals : List Nat, vals.length = ps.length → valueLeaf M ps value vals = pt :=
  fun vals hl => eq_pt_of_mem_univZero (hp vals hl) (hmem vals hl)

/-! ## The cons, value kinds -/

/-- **The laws at the extension that other layers produce** (their transports at a fresh
value-kind cons, and the operations' own installs). -/
structure OwnedLaws (env : Env) (M : Name → List Nat → V) : Prop where
  nat_ops : NatOps env M
  div_mod : DivMod env M
  byte_ops : ByteOps env M
  str_of_list : StrOfListLaw env M
  char_of_nat : CharOfNatLaw env M
  rec_rules : RecRules env M
  tower_ok : ∀ φ : Name → Nat, TowerOk env M φ

omit [SetTheory V] in
theorem ne_of_not_reserved {n p : Name}
    (hn : ConLeche.reservedBasisNames.contains n = false)
    (hp : ConLeche.reservedBasisNames.contains p = true) : n ≠ p := by
  rintro rfl; rw [hn] at hp; exact nomatch hp

/-- **The laws at a value-kind cons**: the transported half, from the prefix model. -/
theorem envLawsS_valueKind (m : EnvModel V env) {c₀ : ConstantInfo} {L : List Nat → V}
    (hfresh : env.find? c₀.name = none)
    (hnres : ConLeche.reservedBasisNames.contains c₀.name = false)
    (hnrec : ∀ cvR mI rP isK rules, c₀ ≠ .recInfo cvR mI rP isK rules)
    (hred : ReduceOps (env.consC c₀) (MWith m.M c₀.name L))
    (hown : OwnedLaws (env.consC c₀) (MWith m.M c₀.name L)) :
    EnvLaws V (env.consC c₀) (MWith m.M c₀.name L) := by
  have hag := agreeOn_MWith (M := m.M) L hfresh
  exact
    { proj_ok := ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh
      rec_ctors := ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh
        fun cvR mI rP isK rules h => absurd h (hnrec cvR mI rP isK rules)
      nat_heads := natHeadsS_cons_offNat m.laws.nat_heads hag
        (ne_of_not_reserved hnres (by decide)) (ne_of_not_reserved hnres (by decide))
        (ne_of_not_reserved hnres (by decide))
      nat_ops := hown.nat_ops
      div_mod := hown.div_mod
      byte_ops := hown.byte_ops
      str_law := strLawS_ext (EnvExtS.consC m.wf hfresh) hag m.laws.str_law
      str_of_list := hown.str_of_list
      char_of_nat := hown.char_of_nat
      eq_law := eqLawS_cons_fresh m.laws.eq_law hag (ne_of_not_reserved hnres (by decide))
      rec_rules := hown.rec_rules
      reduce_ops := hred
      tower_ok := hown.tower_ok
      basis_pinned := basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag
        fun h => by rw [hnres] at h; exact nomatch h }

/-- **The new constant's type law from its rows at the prefix model**: the stored type
resolves in the prefix, so it reads alike in the grown model. -/
theorem constTyS_of_rows (m : EnvModel V env) {c₀ : ConstantInfo} {L : List Nat → V}
    (hfresh : env.find? c₀.name = none)
    (hcr : c₀.toConstantVal.type.constsResolve env = true)
    (hrow : ∀ vals : List Nat, vals.length = c₀.toConstantVal.levelParams.length →
      WellDenotedTy m.M (Level.assign c₀.toConstantVal.levelParams vals) σ₀ ρ₀
          c₀.toConstantVal.type ∧
        L vals ∈ˢ eval m.M (Level.assign c₀.toConstantVal.levelParams vals) σ₀ ρ₀
          c₀.toConstantVal.type) :
    ConstTy (MWith m.M c₀.name L) c₀ := by
  have hag := agreeOn_MWith (M := m.M) L hfresh
  intro vals hl
  obtain ⟨⟨hwd, hty⟩, hmem⟩ := hrow vals hl
  refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
  · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
  · rw [← eval_congr_M hag ρ₀ hcr, MWith_self]; exact hmem

/-- **The harvest's common cons**: the model grown by the leaf `L`, at a fresh non-reserved
value-kind head (no constructor, so its arity law is vacuous: `hnctor`). -/
theorem harvestCons (m : EnvModel V env) {c₀ : ConstantInfo} (L : List Nat → V)
    (hfresh : env.find? c₀.name = none) (hwf₂ : EnvWF (env.consC c₀))
    (hnres : ConLeche.reservedBasisNames.contains c₀.name = false)
    (hnrec : ∀ cvR mI rP isK rules, c₀ ≠ .recInfo cvR mI rP isK rules)
    (hnctor : ∀ cv nP nF T, c₀ ≠ .ctorInfo cv nP nF T)
    (hty : ConstTy (MWith m.M c₀.name L) c₀) (hdef : Defn (MWith m.M c₀.name L) c₀)
    (hred : ReduceOps (env.consC c₀) (MWith m.M c₀.name L))
    (hown : OwnedLaws (env.consC c₀) (MWith m.M c₀.name L))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk (env.consC c₀) (MWith m.M c₀.name L) D) :
    ∃ m' : EnvModel V (env.consC c₀), m'.M = MWith m.M c₀.name L ∧
      m'.lfpBlocks = m.lfpBlocks :=
  ⟨m.consS hwf₂ (agreeOn_MWith L hfresh) hty hdef (CtorArity.of_not_ctor hnctor)
    (envLawsS_valueKind m hfresh hnres hnrec hred hown) hlfp, rfl, rfl⟩

/-! ## The `def` harvest -/

/-- The stored `def` of a run record. -/
abbrev defnC (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint) : ConstantInfo :=
  .defnInfo ⟨cv.name, cv.levelParams, cv.type⟩ value hint

/-- **The `def` harvest** (see the module docstring).  The leaf is the value's value; where
the type is a truth value it is the point. -/
theorem harvestDefn (m : EnvModel V env) {cv : ConstantVal} {value : Expr}
    {hint : ReducibilityHint} {env₂ : Env}
    (hR : ConLeche.Semantics.DeclDefnRun env cv value hint env₂)
    (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hcl : ∀ φ : Name → Nat, HarvestClaims env m.M φ)
    (hown : OwnedLaws env₂
      (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk env₂
      (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)) D) :
    ∃ m' : EnvModel V env₂,
      m'.M = MWith m.M cv.name (valueLeaf m.M cv.levelParams value) ∧
      m'.lfpBlocks = m.lfpBlocks ∧
      (SemPropType m.M cv.levelParams cv.type →
        ∀ vals : List Nat, vals.length = cv.levelParams.length → m'.M cv.name vals = pt) := by
  obtain ⟨type', value', hcv, hvfr, heq2, -, -⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, ⟨stype, u, hst, hens⟩, -⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, -, hvr, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  have hrows : ∀ vals : List Nat,
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        WellDenoted m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ value ∧
        valueLeaf m.M cv.levelParams value vals ∈ˢ
          eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := by
    intro vals
    have hT := sortRow (hcl (Level.assign cv.levelParams vals)) m.wf hst hens hitf hlbt
    have hTy : WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type :=
      ⟨hT.1, IsTy_of_mem_univ hT.2⟩
    exact ⟨hTy, valueRow (hcl _) m.wf hvrun hvde hvhf hvlb hitf hlbt hTy⟩
  have hag := agreeOn_MWith (M := m.M) (valueLeaf m.M cv.levelParams value) hfresh
  have hdef : Defn (MWith m.M cv.name (valueLeaf m.M cv.levelParams value))
      (defnC cv value hint) := by
    intro cv₂ value₂ hint₂ he vals
    injection he with h1 h2
    subst h1; subst h2
    obtain ⟨-, hwd, -⟩ := hrows vals
    exact ⟨by rw [show (defnC cv value hint).name = cv.name from rfl, MWith_self,
        ← eval_congr_M hag ρ₀ hvr]; rfl,
      (WD_congr_M hag ρ₀ hvr).mp hwd⟩
  have hty := constTyS_of_rows (c₀ := defnC cv value hint) m hfresh htr
    fun vals _ => ⟨(hrows vals).1, (hrows vals).2.2⟩
  have hred := reduceOpsS_cons_fresh (c₀ := defnC cv value hint) m.laws.reduce_ops hfresh hag
    (Or.inl fun _ h => nomatch h)
  have hbuild : ∀ (us : List Name) (hwfU : EnvWF ⟨defnC cv value hint :: env.consts, env.tables, us⟩)
      (hownU : OwnedLaws ⟨defnC cv value hint :: env.consts, env.tables, us⟩
        (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)))
      (hlfpU : ∀ D ∈ m.lfpBlocks, LfpOk ⟨defnC cv value hint :: env.consts, env.tables, us⟩
        (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)) D),
      ∃ m' : EnvModel V ⟨defnC cv value hint :: env.consts, env.tables, us⟩,
        m'.M = MWith m.M cv.name (valueLeaf m.M cv.levelParams value) ∧
        m'.lfpBlocks = m.lfpBlocks ∧
        (SemPropType m.M cv.levelParams cv.type →
          ∀ vals : List Nat, vals.length = cv.levelParams.length → m'.M cv.name vals = pt) := by
    intro us hwfU hownU hlfpU
    let hcons : EnvModel V ⟨defnC cv value hint :: env.consts, env.tables, us⟩ :=
      { wf := hwfU
        M := MWith m.M cv.name (valueLeaf m.M cv.levelParams value)
        const_ty := fun n ci hf vals hlen => by
          rw [ConLeche.Env.find?_cons] at hf
          by_cases hne : (defnC cv value hint).name = n
          · rw [ite_eq_left hne] at hf
            obtain rfl := Option.some.inj hf
            subst hne
            exact hty vals hlen
          · rw [ite_eq_right hne] at hf
            have hf' : env.find? n = some ci := hf
            obtain ⟨-, -, hcr, -, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf')
            obtain ⟨⟨hwd, hty'⟩, hmem⟩ := m.const_ty n ci hf' vals hlen
            have hn : (env.find? n).isSome = true := by rw [hf']; rfl
            refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
            · rw [← eval_congr_M hag ρ₀ hcr]; exact hty'
            · rw [← eval_congr_M hag ρ₀ hcr, ← hag n hn]; exact hmem
        defn := fun n cv' val' hint' hf vals => by
          rw [ConLeche.Env.find?_cons] at hf
          by_cases hne : (defnC cv value hint).name = n
          · rw [ite_eq_left hne] at hf
            subst hne
            exact hdef cv' val' hint' (Option.some.inj hf) vals
          · rw [ite_eq_right hne] at hf
            have hf' : env.find? n = some (.defnInfo cv' val' hint') := hf
            obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf')
            obtain ⟨-, -, hcr, -⟩ := hd cv' val' hint' rfl
            obtain ⟨heq, hwd⟩ := m.defn n cv' val' hint' hf' vals
            have hn : (env.find? n).isSome = true := by rw [hf']; rfl
            exact ⟨by rw [← hag n hn, heq, eval_congr_M hag ρ₀ hcr],
              (WD_congr_M hag ρ₀ hcr).mp hwd⟩
        ctor_arity := fun n cv' nP nF T hf vals hlen => by
          rw [ConLeche.Env.find?_cons] at hf
          by_cases hne : (defnC cv value hint).name = n
          · rw [ite_eq_left hne] at hf
            exact nomatch (Option.some.inj hf)
          · rw [ite_eq_right hne] at hf
            have hf' : env.find? n = some (.ctorInfo cv' nP nF T) := hf
            have hn : (env.find? n).isSome = true := by rw [hf']; rfl
            rw [← hag n hn]
            exact m.ctor_arity n cv' nP nF T hf' vals hlen
        laws :=
          { proj_ok := ConLeche.Verify.ProjOkT.cons m.laws.proj_ok m.wf hfresh
            rec_ctors := ConLeche.RecCtorsStored.cons m.laws.rec_ctors hfresh
              fun _ _ _ _ _ h => nomatch h
            nat_heads := natHeadsS_cons_offNat m.laws.nat_heads hag
              (ne_of_not_reserved hnres (by decide)) (ne_of_not_reserved hnres (by decide))
              (ne_of_not_reserved hnres (by decide))
            nat_ops := hownU.nat_ops
            div_mod := hownU.div_mod
            byte_ops := hownU.byte_ops
            str_law := by
              have hstr := strLawS_ext (EnvExtS.consC (c₀ := defnC cv value hint) m.wf hfresh)
                hag m.laws.str_law
              exact hstr
            str_of_list := hownU.str_of_list
            char_of_nat := hownU.char_of_nat
            eq_law := eqLawS_cons_fresh m.laws.eq_law hag (ne_of_not_reserved hnres (by decide))
            rec_rules := hownU.rec_rules
            reduce_ops := hred
            tower_ok := hownU.tower_ok
            basis_pinned := basisPinnedS_cons_fresh m.laws.basis_pinned m.laws.rec_ctors hfresh hag
              fun h => by
                change ConLeche.reservedBasisNames.contains cv.name = true at h
                rw [hnres] at h; exact nomatch h }
        lfpBlocks := m.lfpBlocks
        lfp_ok := hlfpU }
    refine ⟨hcons, rfl, rfl, fun hp vals hl => ?_⟩
    show MWith m.M cv.name (valueLeaf m.M cv.levelParams value) cv.name vals = pt
    rw [MWith_self]
    exact valueLeafS_pt (fun vals _ => (hrows vals).2.2) hp vals hl
  rcases heq2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact hbuild env.natUncert hwf₂ hown hlfp
  · exact hbuild (cv.name :: env.natUncert) hwf₂ hown hlfp

/-! ## The `theorem` harvest

A theorem's leaf is the point: the prop row makes its type a truth value holding the value.
It stores no value, so there is no value law. -/

/-- The stored `theorem` of a run record. -/
abbrev thmC (cv : ConstantVal) : ConstantInfo := .thmInfo ⟨cv.name, cv.levelParams, cv.type⟩

/-- **The `theorem` harvest.** -/
theorem harvestThm (m : EnvModel V env) {cv : ConstantVal} {value : Expr} {env₂ : Env}
    (hR : ConLeche.Semantics.DeclThmRun env cv value env₂)
    (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hcl : ∀ φ : Name → Nat, HarvestClaims env m.M φ)
    (hown : OwnedLaws (env.consC (thmC cv)) (MWith m.M cv.name fun _ => pt))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk (env.consC (thmC cv)) (MWith m.M cv.name fun _ => pt) D) :
    env₂ = env.consC (thmC cv) ∧
    ∃ m' : EnvModel V (env.consC (thmC cv)),
      m'.M = MWith m.M cv.name (fun _ => pt) ∧ m'.lfpBlocks = m.lfpBlocks := by
  obtain ⟨-, type', value', hcv, ⟨stype', u', hst', hens', hiso⟩, hvfr, rfl⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, -, -⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, -, -, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  refine ⟨rfl, ?_⟩
  have hag := agreeOn_MWith (M := m.M) (fun _ => (pt : V)) hfresh
  have hrows : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        (pt : V) ∈ˢ eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := by
    intro vals _
    have hT := sortRow (hcl (Level.assign cv.levelParams vals)) m.wf hst' hens' hitf hlbt
    rw [ConLeche.Level.isEquiv_sound hiso, show Level.eval _ Level.zero = 0 from rfl,
      univ_zero] at hT
    have hTy : WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type :=
      ⟨hT.1, IsTy_of_mem_univ (n := 0) (by rw [univ_zero]; exact hT.2)⟩
    have hv := (valueRow (hcl _) m.wf hvrun hvde hvhf hvlb hitf hlbt hTy).2
    exact ⟨hTy, eq_pt_of_mem_univZero hT.2 hv ▸ hv⟩
  exact harvestCons m (c₀ := thmC cv) _ hfresh hwf₂ hnres (fun _ _ _ _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h) (constTyS_of_rows m hfresh htr hrows)
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h))
    hown hlfp

/-! ## The `opaque` harvest

An opaque constant is stored as an axiom (no value law) whose leaf is its value's value.  A
compiler-trust opaque's identity law (`ReduceOps` at its own name) is its install's
(`Model/ReduceOps`), so it is a premise there. -/

/-- The stored `opaque` of a run record. -/
abbrev opaqueC (cv : ConstantVal) : ConstantInfo := .axiomInfo ⟨cv.name, cv.levelParams, cv.type⟩

/-- **The `opaque` harvest.** -/
theorem harvestOpaque (m : EnvModel V env) {cv : ConstantVal} {value : Expr} {env₂ : Env}
    (hR : ConLeche.Semantics.DeclOpaqueRun env cv value env₂)
    (hwf₂ : EnvWF env₂)
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hcl : ∀ φ : Name → Nat, HarvestClaims env m.M φ)
    (hredOwn : ConLeche.reduceOpNames.contains cv.name = true →
      ReduceOps (env.consC (opaqueC cv))
        (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)))
    (hown : OwnedLaws (env.consC (opaqueC cv))
      (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk (env.consC (opaqueC cv))
      (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)) D) :
    env₂ = env.consC (opaqueC cv) ∧
    ∃ m' : EnvModel V (env.consC (opaqueC cv)),
      m'.M = MWith m.M cv.name (valueLeaf m.M cv.levelParams value) ∧
      m'.lfpBlocks = m.lfpBlocks ∧
      (SemPropType m.M cv.levelParams cv.type →
        ∀ vals : List Nat, vals.length = cv.levelParams.length → m'.M cv.name vals = pt) := by
  obtain ⟨-, type', value', hcv, hvfr, rfl, -⟩ := hR
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, ⟨stype, u, hst, hens⟩, -⟩ := hcv
  obtain ⟨hvlb, hvhf, hannv, -, -, ⟨vtype, hvrun, hvde⟩⟩ := hvfr
  subst hann; subst value'
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  refine ⟨rfl, ?_⟩
  have hag := agreeOn_MWith (M := m.M) (valueLeaf m.M cv.levelParams value) hfresh
  have hrows : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        valueLeaf m.M cv.levelParams value vals ∈ˢ
          eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := by
    intro vals _
    have hT := sortRow (hcl (Level.assign cv.levelParams vals)) m.wf hst hens hitf hlbt
    have hTy : WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type :=
      ⟨hT.1, IsTy_of_mem_univ hT.2⟩
    exact ⟨hTy, (valueRow (hcl _) m.wf hvrun hvde hvhf hvlb hitf hlbt hTy).2⟩
  have hred : ReduceOps (env.consC (opaqueC cv))
      (MWith m.M cv.name (valueLeaf m.M cv.levelParams value)) := by
    by_cases hr : ConLeche.reduceOpNames.contains cv.name = true
    · exact hredOwn hr
    · exact reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag
        (Or.inr fun hm => hr (List.contains_iff_mem.mpr hm))
  obtain ⟨m', hM, hL⟩ := harvestCons m (c₀ := opaqueC cv) _ hfresh hwf₂ hnres
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh htr hrows)
    (Defn.of_not_defn fun _ _ _ h => nomatch h) hred hown hlfp
  refine ⟨m', hM, hL, fun hp vals hl => ?_⟩
  rw [hM, show (opaqueC cv).name = cv.name from rfl, MWith_self]
  exact valueLeafS_pt (fun vals hl => (hrows vals hl).2) hp vals hl

/-! ## The `axiom` harvest

An axiom has no value: its leaf `A` and its membership at the stored type (read at the prefix
model) are the branch's premises (`Model/AxiomPin`, `Model/AxiomReduce`).  Where the type is
a truth value the leaf is the point (`axiomLeaf`), which the membership gives too.  No leaf
grading, closedness or parameter footprint is asked: a leaf is a set. -/

/-- The stored axiom of a `ConstantValRun`. -/
abbrev axiomC (cv : ConstantVal) (type' : Expr) : ConstantInfo :=
  .axiomInfo ⟨cv.name, cv.levelParams, type'⟩

/-- **The `axiom` harvest.** -/
theorem harvestAxiom (m : EnvModel V env) {cv : ConstantVal} {type' : Expr}
    {A : List Nat → V}
    (hcv : ConLeche.Semantics.ConstantValRun env cv type')
    (hwf₂ : EnvWF (env.consC (axiomC cv type')))
    (hnres : ConLeche.reservedBasisNames.contains cv.name = false)
    (hcl : ∀ φ : Name → Nat, HarvestClaims env m.M φ)
    (hmemA : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      A vals ∈ˢ eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ type')
    (hnotreduce : cv.name ∉ ConLeche.reduceOpNames)
    (hown : OwnedLaws (env.consC (axiomC cv type'))
      (MWith m.M cv.name (axiomLeaf m.M cv.levelParams type' A)))
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk (env.consC (axiomC cv type'))
      (MWith m.M cv.name (axiomLeaf m.M cv.levelParams type' A)) D) :
    ∃ m' : EnvModel V (env.consC (axiomC cv type')),
      m'.M = MWith m.M cv.name (axiomLeaf m.M cv.levelParams type' A) ∧
      m'.lfpBlocks = m.lfpBlocks ∧
      (SemPropType m.M cv.levelParams type' →
        ∀ vals : List Nat, m'.M cv.name vals = pt) ∧
      (¬ SemPropType m.M cv.levelParams type' → m'.M cv.name = A) := by
  obtain ⟨hfind, -, hlbt, hitf, hann, -, htr, ⟨stype, u, hst, hens⟩, -⟩ := hcv
  subst hann
  have hfresh : env.find? cv.name = none := Option.isNone_iff_eq_none.mp hfind
  have hag := agreeOn_MWith (M := m.M) (axiomLeaf m.M cv.levelParams cv.type A) hfresh
  have hrows : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        axiomLeaf m.M cv.levelParams cv.type A vals ∈ˢ
          eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := by
    intro vals hl
    have hT := sortRow (hcl (Level.assign cv.levelParams vals)) m.wf hst hens hitf hlbt
    refine ⟨⟨hT.1, IsTy_of_mem_univ hT.2⟩, ?_⟩
    unfold axiomLeaf
    split
    · next hp => exact eq_pt_of_mem_univZero (hp vals hl) (hmemA vals hl) ▸ hmemA vals hl
    · exact hmemA vals hl
  obtain ⟨m', hM, hL⟩ := harvestCons m (c₀ := axiomC cv cv.type) _ hfresh hwf₂ hnres
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh htr hrows)
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inr hnotreduce)) hown hlfp
  refine ⟨m', hM, hL, fun hp vals => ?_, fun hp => ?_⟩
  · rw [hM]; show MWith m.M cv.name _ cv.name vals = pt
    rw [MWith_self, axiomLeaf, ite_eq_left hp]
  · rw [hM]; show MWith m.M cv.name _ cv.name = A
    rw [MWith_self, axiomLeaf, ite_eq_right hp]

end ConLeche.Model
