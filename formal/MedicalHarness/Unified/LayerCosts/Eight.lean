import MedicalHarness.Unified.LayerCosts.Strong
import MedicalHarness.Unified.LayerCosts.Separation

/-! 含正反入口的八律分量。固定两个反支后件为真。
    正支用强项计两律，反支各用一次撤项和一次补项，两个拒绝各用一次加项。
    这些位置在同一份任意实现上同时可删，隐项的数目、分属和层数均未预设。 -/
namespace MedicalHarness.Unified.LayerCosts.Section.Eight
open Global Global.Joint Irredundance Irredundance.Factor
open scoped Classical

variable {A : Type} {visible old small : Val A → Prop} {f : Pin A}
    {D : List A} {x a b c d i j : A} {M : Val A}
    {α : Alphabet} {rs : List (Clause A α.sym)}

/-- 为一个反支后件取两处反例。第一处可补该后件或撤 i，第二处只补后件且没有 i。 -/
def tests (old visible : Val A → Prop) (a b i j c : A) :=
  (∃ v, Hole old visible v c ∧ old (erase v i) ∧ ¬v j ∧ ¬v a ∧ ¬v b) ∧
    ∃ w, Hole old visible w c ∧ ¬w i ∧ ¬w a ∧ ¬w b

/-- 反支所取的两律。一条直接读 i，另一条不读 i 而直接给 c。 -/
private theorem negative (e : Exact rs old visible α.legal)
    (g : Pin α.sym) (data : tests old visible a b i j c)
    (off : f.off i) (yes : f.yes c) (diff : c ≠ d) :
    ∃ r ∈ (f.both g).gone rs, ∃ s ∈ (f.both g).gone rs,
      (Sum.inl i ∈ r.needs ∧ Sum.inl j ∉ r.needs ∧ r.gives ≠ some (.inl d) ∧
        Sum.inl a ∉ r.needs ∧ Sum.inl b ∉ r.needs) ∧
      (s.gives = some (.inl c) ∧ Sum.inl i ∉ s.needs ∧
        Sum.inl a ∉ s.needs ∧ Sum.inl b ∉ s.needs) := by
  obtain ⟨⟨v,⟨bad,leg,full,absent⟩,cut,out,na,nb⟩,⟨w,⟨bad',leg',full',_⟩,away,ha,hb⟩⟩ := data
  obtain ⟨r,m,front,_,stuck,head⟩ := first_read e bad leg full cut (fun h => absent h.1)
  have read : Sum.inl i ∈ r.needs := Classical.byContradiction fun no =>
    stuck (fun t k => ⟨front t k,fun eq => no (eq ▸ k)⟩)
  have other : r.gives ≠ some (.inl d) := by
    rcases head with h|⟨z,h,_⟩
    · simp [h,diff]
    · simp [h]
  obtain ⟨s,n,give,vr,_⟩ := e.fire bad' leg' full'
  have goneR : r ∈ (f.both g).gone rs :=
    List.mem_filter.mpr ⟨m,decide_eq_true (.inr ⟨_,read,off⟩)⟩
  have goneS : s ∈ (f.both g).gone rs :=
    List.mem_filter.mpr ⟨n,decide_eq_true (.inl ⟨_,give,yes⟩)⟩
  exact ⟨r,goneR,s,goneS,⟨read,fun h => out (front _ h),other,fun h => na (front _ h),
    fun h => nb (front _ h)⟩,give,fun h => away (vr _ h),
    fun h => ha (vr _ h), fun h => hb (vr _ h)⟩

/-- 截面上的每个模型可保留原值，添齐正支的背景，仍缺两个出口中的至少一个。 -/
def extend (old visible : Val A → Prop) (f : Pin A) (D : List A) (a b : A) :=
  ∀ v, visible v → old (f.fill v) →
    ∃ u, old u ∧ sub (f.fill v) u ∧ contains u D ∧ ¬(u a ∧ u b)

/-- 给截面正项另添一项即违反拒绝。实际失败的律在截面最小隐闭包上触发，
    其隐前件与可见前件可以分别用反模型覆盖，故不能承担正支的强项费用。 -/
private theorem denial (e : Exact rs old visible α.legal)
    (g : Pin α.sym) (root : old f.yes) (lift : ∃ u, old u ∧ sub f.yes u ∧ contains u D ∧ ¬(u a ∧ u b))
    (y z : A) (off : f.off y) (away : f.off z) (ne : z ≠ y)
    (single : ∃ u, old u ∧ contains u D ∧ u y ∧ ¬(u a ∧ u b))
    (legal : visible (put f.yes y)) (bad : ¬old (put f.yes y)) :
    ∃ r ∈ (f.both g).gone rs, Sum.inl y ∈ r.needs ∧ Sum.inl z ∉ r.needs ∧
      ¬Strong.paid rs old α.legal D x a b r := by
  obtain ⟨_,w,hw,ok⟩ := (e.iff _).mp root
  have fail : ¬Models rs (put f.yes y) (H rs f.yes) :=
    fun h => bad ((e.iff _).mpr ⟨legal,_,e.down _ _ hw (h_sound ok),h⟩)
  obtain ⟨r,m,lost⟩ : ∃ r ∈ rs, ¬obey (Sum.elim (put f.yes y) (H rs f.yes)) r := by
    simpa only [Models,Classical.not_forall,exists_prop] using fail
  obtain ⟨on,out⟩ := miss lost
  obtain ⟨front,back⟩ := body.mp on
  have read : Sum.inl y ∈ r.needs := by
    apply Classical.byContradiction
    intro absent
    have prior : vis r f.yes := fun t k =>
      (front t k).resolve_right fun eq => absent (eq ▸ k)
    obtain ⟨t,give,hit⟩ := e.model root r m (body.mpr ⟨prior,back⟩)
    apply out t give
    cases t with
    | inl u => exact Or.inl hit
    | inr u => exact hit
  refine ⟨r,List.mem_filter.mpr ⟨m,decide_eq_true (.inr ⟨_,read,off⟩)⟩,read,
    fun h => (front z h).elim away.2 ne,?_⟩
  intro paid
  apply Strong.excludes e paid
  obtain ⟨u,valid,larger,base,lacks⟩ := lift
  rintro (t|t) h
  · rcases front t h with k|rfl
    · exact ⟨u,valid,base,lacks,larger _ k⟩
    · obtain ⟨v,vm,vb,hit,miss⟩ := single
      exact ⟨v,vm,vb,miss,hit⟩
  · exact ⟨u,valid,base,lacks,h_mono rs larger _ (back t h)⟩

/-- 通用分离。反支入口 i、j 可以另有前件，正支可用任意背景 D。
    只要求各试验和截面延拓同时成立。不要求各块单独分配隐项。 -/
theorem removal
    (down : ∀ s t, visible t → sub s t → visible s)
    (valid : ∀ v, visible v → visible (f.fill v))
    (eq : small = projection visible old f) (root : old f.yes)
    (row : Strong.Row old D x a b M) (shut : sub M f.off)
    (ab : a ≠ b) (top : M a ∧ M b)
    (cuts : f.off i ∧ f.off j ∧ ¬M i ∧ ¬M j)
    (targets : f.yes c ∧ f.yes d ∧ c ≠ d)
    (left : tests old visible a b i j c) (right : tests old visible a b j i d)
    (badA : visible (put f.yes a) ∧ ¬old (put f.yes a))
    (badB : visible (put f.yes b) ∧ ¬old (put f.yes b))
    (lift : extend old visible f D a b) :
    Removal visible old small 8 := by
  intro α rs e
  let deny : Val α.sym := fun z => Strong.forces rs old α.legal D a b (.inr z)
  let g := hiddenPin α rs f deny
  let gone := (f.both g).gone rs
  have unchanged : f.fill f.yes = f.yes := by
    funext t
    exact propext ⟨fun h => h.elim id And.left,Or.inl⟩
  have ok : visible f.yes := ((e.iff _).mp root).1
  have here : old (f.fill f.yes) := unchanged.symm ▸ root
  have lifted := lift _ ok here
  rw [unchanged] at lifted
  have never (v) (hv : visible v) (ov : old (f.fill v)) (z) (sz : deny z) :
      ¬H rs (f.fill v) z := by
    obtain ⟨u,h,larger,base,lacks⟩ := lift v hv ov
    obtain ⟨_,w,hw,m⟩ := (e.iff _).mp h
    exact fun k => lacks (sz u w h base hw m (h_sound m z (h_mono rs larger z k)))
  refine ⟨f,deny,valid,⟨_,here⟩,never,eq,?_⟩
  have cap := (Strong.closed e row down).2.2
  let paid := Strong.paid rs old α.legal D x a b
  have inside (r) (u : paid r) : contains (SupportPath.ext rs M) r.needs :=
    fun z h => cap z (u.2.1 z h)
  have remove (r) (u : paid r) : r ∈ gone := by
    refine List.mem_filter.mpr ⟨u.1,decide_eq_true (.inr ?_)⟩
    obtain ⟨z,m,strong⟩ := u.2.2
    refine ⟨z,m,?_⟩
    cases z with
    | inl t => exact shut t (inside _ u _ m)
    | inr t =>
      have off := never _ ok here t strong
      rw [unchanged] at off
      exact ⟨Or.inr strong,off⟩
  have excludes (r) (u : paid r) (t) (yes : f.yes t) :
      r.gives ≠ some (.inl t) := by
    obtain ⟨v,out,on⟩ := e.model row.model r u.1 (inside r u)
    intro h
    rw [Option.some.inj (out.symm.trans h)] at on
    exact (shut t on).2 yes
  obtain ⟨oi,oj,ni,nj⟩ := cuts
  obtain ⟨yc,yd,cd⟩ := targets
  obtain ⟨r,s,pr,ps,diff,_⟩ := Strong.two_outputs down e row
  obtain ⟨ki,mi,hc,mc,⟨ri,inj,nid,nia,nib⟩,gc,nci,nca,ncb⟩ := negative e g left oi yc cd
  obtain ⟨kj,mj,hd,md,⟨rj,_,njc,nja,njb⟩,gd,ndj,nda,ndb⟩ := negative e g right oj yd cd.symm
  have proofA : ∃ u, old u ∧ contains u D ∧ u a ∧ ¬(u a ∧ u b) := by
    obtain ⟨u,h,hD,ha,hb⟩ := row.left
    exact ⟨u,h,hD,ha,fun both => hb both.2⟩
  have proofB : ∃ u, old u ∧ contains u D ∧ u b ∧ ¬(u a ∧ u b) := by
    obtain ⟨u,h,hD,hb,ha⟩ := row.right
    exact ⟨u,h,hD,hb,fun both => ha both.1⟩
  obtain ⟨ka,ma,ra,nab,freeA⟩ := denial (x:=x) e g root lifted a b
    (shut _ top.1) (shut _ top.2) ab.symm proofA badA.1 badA.2
  obtain ⟨kb,mb,rb,_,freeB⟩ := denial (x:=x) e g root lifted b a
    (shut _ top.2) (shut _ top.1) ab proofB badB.1 badB.2
  have apart (t) (p : paid t) : t ∉ [ki,kj,hc,hd,ka,kb] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ni (inside _ p _ ri)
    · exact nj (inside _ p _ rj)
    · exact excludes _ p _ yc gc
    · exact excludes _ p _ yd gd
    · exact freeA p
    · exact freeB p
  have six : [ki,kj,hc,hd,ka,kb].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      not_false_eq_true,and_true]
    exact ⟨⟨fun h => inj (h.symm ▸ rj),fun h => nci (h ▸ ri),fun h => nid (h.symm ▸ gd),
        fun h => nia (h.symm ▸ ra),fun h => nib (h.symm ▸ rb)⟩,
      ⟨fun h => njc (h.symm ▸ gc),fun h => ndj (h ▸ rj),fun h => nja (h.symm ▸ ra),
        fun h => njb (h.symm ▸ rb)⟩,
      ⟨fun h => cd (Sum.inl.inj (Option.some.inj (gc.symm.trans (h.symm ▸ gd)))),
        fun h => nca (h.symm ▸ ra),fun h => ncb (h.symm ▸ rb)⟩,
      ⟨fun h => nda (h.symm ▸ ra),fun h => ndb (h.symm ▸ rb)⟩,fun h => nab (h.symm ▸ rb)⟩
  have eight : [r,s,ki,kj,hc,hd,ka,kb].Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim
      (fun eq => diff (congrArg Law.gives eq)) (apart _ pr),
      List.nodup_cons.mpr ⟨apart _ ps,six⟩⟩
  have includeAll : ∀ t ∈ [r,s,ki,kj,hc,hd,ka,kb], t ∈ gone := by
    simp only [List.forall_mem_cons]
    exact ⟨remove r pr,remove s ps,mi,mj,mc,md,ma,mb,by simp⟩
  exact count eight Eq (fun t h => ⟨t,includeAll _ h,rfl⟩)
    (fun _ _ _ _ _ a b => a.trans b.symm)

/-- 直接接回给定的显律，不复用余表的隐名。 -/
private theorem direct (visible : Val A → Prop) (rows : List (Law A)) :
    Cost visible (table visible rows) rows.length := by
  let α : Alphabet := ⟨Empty,id,fun x => x.elim,fun x => x.elim,[],fun x => x.elim⟩
  let copy := fun r : Law A =>
    (⟨r.needs.map Sum.inl,r.gives.map Sum.inl⟩ : Clause A α.sym)
  have same (v) (w : Val α.sym) (r : Law A) :
      obey (Sum.elim v w) (copy r) ↔ obey v r := by
    obtain ⟨b,_|h⟩ := r <;> simp [copy,obey,contains]
  refine ⟨α,rows.map copy,⟨fun _ _ _ _ x => Empty.elim x,?_⟩,by simp⟩
  intro v
  constructor
  · rintro ⟨hv,all⟩
    refine ⟨hv,fun _ => False,fun x => Empty.elim x,?_⟩
    intro r m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (same _ _ _).mpr (all t mt)
  · rintro ⟨hv,w,_,all⟩
    exact ⟨hv,fun r m => (same _ w r).mp (all _ (List.mem_map.mpr ⟨r,m,rfl⟩))⟩

theorem gap (rules : List (Law A)) (size : rules.length = 8)
    (cut : Removal visible old small 8)
    (split : ∀ v, old v ↔ small v ∧ table visible rules v) :
    Gap visible old small 8 := by
  apply discount cut
  intro n plan
  have cost := direct visible rules
  rw [size] at cost
  exact attach split plan cost

/-! 47076 分量。位置固定为有号键，余表任意，可含任意多组互斥条件。 -/
def block : List (Law Int) :=
  [⟨[64809,64810,64815,64816],some 64814⟩,
   ⟨[64809,64810,64815,64816],some 64817⟩,
   ⟨[64809,64810,-64815],some 64818⟩,
   ⟨[64809,64810,-64815],some 64819⟩,
   ⟨[64809,64810,-64816],some 64818⟩,
   ⟨[64809,64810,-64816],some 64819⟩,
   ⟨[64814,64818],none⟩,⟨[64817,64819],none⟩]

def pin (s : List Int) : Pin Int :=
  ⟨(· ∈ s),fun t => t.natAbs ∈ [64809,64810,64814,64815,64816,64817,64818,64819]⟩

abbrev low := pin [64818,64819]
abbrev context := pin [64809,64810,64816,64818,64819]

variable {rest : List (Law Int)}

private theorem split (v : Val Int) :
    table Replay.consistent (rest ++ block) v ↔
    table Replay.consistent rest v ∧ table Replay.consistent block v := by
  simp only [table,List.forall_mem_append]
  exact ⟨fun ⟨h,x,y⟩ => ⟨⟨h,x⟩,h,y⟩,fun ⟨⟨h,x⟩,_,y⟩ => ⟨h,x,y⟩⟩

private theorem local_model (free : Panel.untouched low rest)
    (used : ∀ r ∈ rest, r.needs ≠ []) {v : Val Int}
    (isolated : ∀ x, v x → low.no x)
    (legal : Replay.consistent v)
    (ok : ∀ r ∈ block, obey v r) :
    table Replay.consistent (rest ++ block) v := by
  apply (split v).mpr
  refine ⟨⟨legal,?_⟩,legal,ok⟩
  intro r m on
  obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ (used r m)
  exact ((free _ m _ (.inl h)).2 (isolated x (on _ h))).elim

private theorem low_valid (v) (ok : Replay.consistent v) :
    Replay.consistent (low.fill v) := by
  apply Panel.signed _ v ok
  simp [low,pin,Pin.off,or_imp,forall_and]

private theorem quiet (v) : ∀ r ∈ block, obey (low.fill v) r := by
  simp [block,obey,contains,low,pin,Pin.fill]

private theorem reduced (free : Panel.untouched low rest) :
    table Replay.consistent rest =
      projection Replay.consistent (table Replay.consistent (rest ++ block)) low := by
  funext v
  apply propext
  unfold projection
  rw [split]
  constructor
  · rintro ⟨leg,h⟩
    exact ⟨leg,⟨low_valid _ leg,(Panel.preserved free v).mpr h⟩,low_valid _ leg,quiet _⟩
  · exact fun ⟨leg,⟨_,h⟩,_⟩ => ⟨leg,(Panel.preserved free v).mp h⟩

private theorem extend_block (free : Panel.untouched low rest) :
    extend (table Replay.consistent (rest ++ block)) Replay.consistent low
      [64809,64810,64816] 64814 64817 := by
  intro v ok model
  have valid : Replay.consistent (context.fill v) := by
    apply Panel.signed _ v ok
    simp [context,pin,Pin.off,or_imp,forall_and]
  have direct : Panel.untouched context rest := by
    intro r h x hx
    have no := (free _ h _ hx).2
    have sub : ∀ y, context.yes y → low.no y := by simp [context,low,pin,or_imp,forall_and]
    exact ⟨fun w => no (sub x w),no⟩
  have unchanged := (Panel.preserved free v).mp ((split _).mp model).1.2
  have keep := (Panel.preserved direct v).mpr unchanged
  refine ⟨context.fill v,(split _).mpr ⟨⟨valid,keep⟩,valid,?_⟩,?_,?_,?_⟩
  · simp [block,obey,contains,context,pin,Pin.fill]
  · rintro y (t|t)
    · have sub : ∀ y, low.yes y → context.yes y := by simp [context,low,pin]
      exact Or.inl (sub y t)
    · exact Or.inr t
  · simp [contains,context,pin,Pin.fill]
  · simp [context,pin,Pin.fill]

private def top : Val Int := (· ∈ [64809,64810,64815,64816,64814,64817])

private theorem positive (free : Panel.untouched low rest) (used : ∀ r ∈ rest, r.needs ≠ []) :
    Strong.Row (table Replay.consistent (rest ++ block)) [64809,64810,64816] 64815 64814 64817 top := by
  constructor
  · apply local_model free used
    all_goals simp [top,pin,low,Replay.consistent,block,obey,contains,or_imp,forall_and]
  · simp [top,contains]
  · simp [top]
  · intro v ok base hit
    have forced := ((split _).mp ok).2.2
    simp only [block,List.forall_mem_cons] at forced
    have f := forced.1
    have g := forced.2.1
    simp [contains,obey] at base f g
    exact ⟨f base.1 base.2.1 hit base.2.2,g base.1 base.2.1 hit base.2.2⟩
  · refine ⟨(· ∈ [64809,64810,64816,64814]), local_model free used ?_ ?_ ?_, ?_, ?_, ?_⟩
    all_goals simp [pin,low,Replay.consistent,block,obey,contains,or_imp,forall_and]
  · refine ⟨(· ∈ [64809,64810,64816,64817]), local_model free used ?_ ?_ ?_, ?_, ?_, ?_⟩
    all_goals simp [pin,low,Replay.consistent,block,obey,contains,or_imp,forall_and]

private theorem probes (free : Panel.untouched low rest) (used : ∀ r ∈ rest, r.needs ≠ []) :
    let old := table Replay.consistent (rest ++ block)
    tests old Replay.consistent 64814 64817 (-64815) (-64816) 64818 ∧
    tests old Replay.consistent 64814 64817 (-64816) (-64815) 64819 := by
  intro old
  have fail {v : Val Int} (bad : ¬∀ r ∈ block, obey v r) : ¬old v :=
    fun h => bad ((split _).mp h).2.2
  constructor
  · refine ⟨⟨(· ∈ [64809,64810,-64815,64819]),⟨fail ?_,?_,local_model free used ?_ ?_ ?_,?_⟩,
      local_model free used ?_ ?_ ?_,?_,?_,?_⟩,
      (· ∈ [64809,64810,-64816,64819]),⟨fail ?_,?_,local_model free used ?_ ?_ ?_,?_⟩,?_,?_,?_⟩
    all_goals simp [low,pin,Replay.consistent,block,obey,contains,put,erase,or_imp,forall_and]
  · refine ⟨⟨(· ∈ [64809,64810,-64816,64818]),⟨fail ?_,?_,local_model free used ?_ ?_ ?_,?_⟩,
      local_model free used ?_ ?_ ?_,?_,?_,?_⟩,
      (· ∈ [64809,64810,-64815,64818]),⟨fail ?_,?_,local_model free used ?_ ?_ ?_,?_⟩,?_,?_,?_⟩
    all_goals simp [low,pin,Replay.consistent,block,obey,contains,put,erase,or_imp,forall_and]

/-- 余表任意，假定它不涉及这个分量的键且空可见赋值可行。
    计价对任意有限隐字母表及任何层数的候选均成立。 -/
theorem separate (rest : List (Law Int)) (free : Panel.untouched low rest)
    (used : ∀ r ∈ rest, r.needs ≠ []) :
    Gap Replay.consistent (table Replay.consistent (rest ++ block))
      (table Replay.consistent rest) 8 := by
  apply gap block rfl _ split
  obtain ⟨left,right⟩ := probes free used
  have fail {v : Val Int} (bad : ¬∀ r ∈ block, obey v r) :
      ¬table Replay.consistent (rest ++ block) v := fun h => bad ((split _).mp h).2.2
  refine removal (fun _ _ h le y yes no => h y (le _ yes) (le _ no))
    low_valid (reduced free) (local_model free used ?_ ?_ ?_)
    (positive free used) ?_ (by decide) ?_ ?_ ?_ left right ⟨?_,fail ?_⟩ ⟨?_,fail ?_⟩
    (extend_block free)
  all_goals simp [low,pin,top,sub,Within,Pin.off,Replay.consistent,block,obey,contains,put,
    or_imp,forall_and]

end MedicalHarness.Unified.LayerCosts.Section.Eight
