

$c GodLinearEval $.
cgd-lineval $a class GodLinearEval ( W , I , A ) $.
${
  $d z W $.  $d z I $.  $d z A $.
  $( GOD1TEXT:212847:213150 $)
  df-gd-lineval $a |- GodLinearEval ( W , I , A ) = ( z e. ( Base ` ( ( Scalar
    ` W ) freeLMod I ) ) |-> ( W gsum ( z oF ( .s ` W ) A ) ) ) $.
$}
${
  $( GOD1TEXT:212847:213150 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z J $.
  gd-linear-evaluation-value-is-sum-of-scalar-multiples $p |- ( U e. ( Base `
    ( ( Scalar ` W ) freeLMod I ) ) -> ( GodLinearEval ( W , I , A ) ` U ) = (
    W gsum ( U oF ( .s ` W ) A ) ) ) $=
    vz cU cW vz cv cA cW cvsca cfv cof co cgsu co cW cU cA cW cvsca cfv cof co
    cgsu co cW csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval vz cv cU wceq
    vz cv cA cW cvsca cfv cof co cU cA cW cvsca cfv cof co cW cgsu vz cv cU cA
    cW cvsca cfv cof oveq1 oveq2d vz cA cI cW df-gd-lineval cW cU cA cW cvsca
    cfv cof co cgsu ovex fvmpt
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z J $.
  gd-linear-evaluation-map-is-a-module-homomorphism $p |- ( ( W e. LMod /\ I
    e. _V /\ A : I --> ( Base ` W ) ) -> GodLinearEval ( W , I , A ) e. ( ( (
    Scalar ` W ) freeLMod I ) LMHom W ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vz cA cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW cvsca cfv cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cI cvv cW csca cfv cI cfrlm co eqid cW
    csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW cvsca cfv eqid vz cA
    cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv eqidd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp3 syl frlmup1
  $.
$}
${
  $( GOD1TEXT:212847:213150 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z J $.
  gd-linear-evaluation-is-function-from-coefficients-to-vectors $p |- ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> GodLinearEval ( W , I , A )
    : ( Base ` ( ( Scalar ` W ) freeLMod I ) ) --> ( Base ` W ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vz cA cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW
    cvsca cfv cA cI cW cgd-lineval cW csca cfv cI cfrlm co cI cvv cW csca cfv
    cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW
    cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv eqidd cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW
    cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl frlmup1 cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cW csca cfv cI cfrlm co cW cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid lmhmf syl
  $.
$}
${
  $( GOD1TEXT:215618:215885 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z J $.
  gd-range-of-linear-evaluation-is-span-of-the-family $p |- ( ( W e. LMod /\ I
    e. _V /\ A : I --> ( Base ` W ) ) -> ran GodLinearEval ( W , I , A ) = ( (
    LSpan ` W ) ` ran A ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vz cA cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW cvsca cfv cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cI cW clspn cfv cvv cW csca cfv cI
    cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW
    cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv eqidd cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW
    cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl cW clspn cfv eqid
    frlmup3
  $.
$}
${
  $( GOD1PRF:215885:216441 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z J $.
  gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector $p |- ( (
    ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ J e. I ) -> (
    GodLinearEval ( W , I , A ) ` ( ( ( Scalar ` W ) unitVec I ) ` J ) ) = ( A
    ` J ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel wa vz cA cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW cvsca cfv cW
    csca cfv cI cuvc co cA cI cW cgd-lineval cW csca cfv cI cfrlm co cI cvv cJ
    cW csca cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs
    cfv eqid cW cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf simp1 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI
    cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel
    wa cW csca cfv eqidd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ
    cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv
    cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp3 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel
    simpr cW csca cfv cI cuvc co eqid frlmup2
  $.
$}
${
  $( GOD1TEXT:212847:213150 $)
  gd-finite-coefficient-module-carrier-is-the-full-finite-power $p |- ( I e.
    Fin -> ( ( Base ` ( Scalar ` W ) ) ^m I ) = ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) ) $=
    cW csca cfv cvv wcel cI cfn wcel cW csca cfv cbs cfv cI cmap co cW csca
    cfv cI cfrlm co cbs cfv wceq cW csca fvex cW csca cfv cW csca cfv cI cfrlm
    co cI cW csca cfv cbs cfv cvv cW csca cfv cI cfrlm co eqid cW csca cfv cbs
    cfv eqid frlmfibas mpan
  $.
$}
${
  $( GOD1TEXT:215618:215885 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u X $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x X $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-finite-linear-combination-characterizes-membership-in-span $p |- ( ( W e.
    LMod /\ I e. Fin /\ A : I --> ( Base ` W ) ) -> ( X e. ( ( LSpan ` W ) ` (
    A " I ) ) <-> E. z e. ( ( Base ` ( Scalar ` W ) ) ^m I ) X = ( W gsum ( z
    oF ( .s ` W ) A ) ) ) ) $=
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cW csca cfv
    cW cvsca cfv vz cA cI cW csca cfv cbs cfv cW cW clspn cfv cX cW csca cfv
    c0g cfv cW clspn cfv eqid cW cbs cfv eqid cW csca cfv cbs cfv eqid cW csca
    cfv eqid cW csca cfv c0g cfv eqid cW cvsca cfv eqid cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a
    id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cW clmod wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp1 syl cW clmod
    wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cI cfn wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp2 syl elfilspd
  $.
$}
${
  $( GOD1TEXT:233127:233594 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u X $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x X $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-finitely-supported-linear-combination-characterizes-membership-in-span $p
    |- ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( X e. ( (
    LSpan ` W ) ` ( A " I ) ) <-> E. z e. ( ( Base ` ( Scalar ` W ) ) ^m I ) (
    z finSupp ( 0g ` ( Scalar ` W ) ) /\ X = ( W gsum ( z oF ( .s ` W ) A ) )
    ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW cbs cfv cW csca cfv
    cW cvsca cfv vz cA cI cW csca cfv cbs cfv cW cW clspn cfv cvv cX cW csca
    cfv c0g cfv cW clspn cfv eqid cW cbs cfv eqid cW csca cfv cbs cfv eqid cW
    csca cfv eqid cW csca cfv c0g cfv eqid cW cvsca cfv eqid cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl ellspd
  $.
$}

${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-linear-evaluation-adds-the-coefficient-tuples $p |- ( ( ( W e. LMod /\ I
    e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) -> (
    GodLinearEval ( W , I , A ) ` ( U ( +g ` ( ( Scalar ` W ) freeLMod I ) ) N
    ) ) = ( ( GodLinearEval ( W , I , A ) ` U ) ( +g ` W ) ( GodLinearEval ( W
    , I , A ) ` N ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW cghm co wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel cU cN cW
    csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW cplusg cfv co wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval cW csca cfv
    cI cfrlm co cW cghm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmghm syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cN cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel simp3 syl cW csca cfv cI cfrlm co cplusg cfv cW
    cplusg cfv cW csca cfv cI cfrlm co cW cU cA cI cW cgd-lineval cN cW csca
    cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv
    cI cfrlm co cplusg cfv eqid cW cplusg cfv eqid ghmlin syl3anc
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-coefficient-addition-is-pointwise-ring-addition $p |- ( ( ( W e. LMod /\
    I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) -> ( U (
    +g ` ( ( Scalar ` W ) freeLMod I ) ) N ) = ( U oF ( +g ` ( Scalar ` W ) )
    N ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cplusg cfv cW csca cfv cI cfrlm co cplusg cfv
    cW csca cfv cU cN cI cvv cvv cW csca cfv cI cfrlm co cW csca cfv cI cfrlm
    co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW csca fvexd cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp3
    syl cW csca cfv cplusg cfv eqid cW csca cfv cI cfrlm co cplusg cfv eqid
    frlmplusgval
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-linear-evaluation-scales-the-coefficient-tuple $p |- ( ( ( W e. LMod /\ I
    e. _V /\ A : I --> ( Base ` W ) ) /\ Q e. ( Base ` ( Scalar ` W ) ) /\ U
    e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) -> ( GodLinearEval ( W , I ,
    A ) ` ( Q ( .s ` ( ( Scalar ` W ) freeLMod I ) ) U ) ) = ( Q ( .s ` W ) (
    GodLinearEval ( W , I , A ) ` U ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv
    wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cQ cW csca cfv cI cfrlm co csca cfv
    cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cQ cU cW csca cfv cI
    cfrlm co cvsca cfv co cA cI cW cgd-lineval cfv cQ cU cA cI cW cgd-lineval
    cfv cW cvsca cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA
    cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cQ cW csca cfv cbs cfv wcel cQ cW csca
    cfv cI cfrlm co csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cQ cW csca
    cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW csca cfv cbs cfv cW csca cfv cI cfrlm co csca
    cfv cbs cfv cQ cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW csca
    cfv cW csca cfv cI cfrlm co csca cfv cbs cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co
    cbs cfv wcel w3a cW csca cfv cvv wcel cI cvv wcel cW csca cfv cW csca cfv
    cI cfrlm co csca cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW csca fvexd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca
    cfv cW csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid
    frlmsca syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel simp3 syl cW csca cfv
    cI cfrlm co csca cfv cbs cfv cW csca cfv cI cfrlm co cW cW csca cfv cI
    cfrlm co cvsca cfv cW cvsca cfv cW csca cfv cI cfrlm co cbs cfv cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co csca cfv cQ cU cW csca cfv cI cfrlm co
    csca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co cvsca cfv eqid cW cvsca cfv
    eqid lmhmlin syl3anc
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-scaled-coefficient-at-an-index-is-left-ring-multiple $p |- ( ( ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ Q e. ( Base ` ( Scalar ` W
    ) ) /\ U e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) /\ J e. I ) -> ( (
    Q ( .s ` ( ( Scalar ` W ) freeLMod I ) ) U ) ` J ) = ( Q ( .r ` ( Scalar `
    W ) ) ( U ` J ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv
    wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cJ cI wcel wa cQ cW csca
    cfv cI cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cvsca cfv cW
    csca cfv cmulr cfv cI cJ cW csca cfv cbs cfv cvv cU cW csca cfv cI cfrlm
    co cW csca cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW
    csca cfv cbs cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cJ cI
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cJ cI wcel simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cQ cW csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cQ cW csca cfv cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm
    co cbs cfv wcel w3a cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel simp3 syl syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cU cW csca cfv cI cfrlm co cbs cfv wcel w3a cJ cI wcel simpr cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cmulr cfv eqid frlmvscaval
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-two-scaled-linear-combinations-evaluate-from-the-combined-coefficients $p
    |- ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( ( Q e. (
    Base ` ( Scalar ` W ) ) /\ D e. ( Base ` ( Scalar ` W ) ) ) /\ ( U e. (
    Base ` ( ( Scalar ` W ) freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) ) ) ) -> ( ( ( Q ( .s ` ( ( Scalar ` W ) freeLMod I ) ) U )
    ( +g ` ( ( Scalar ` W ) freeLMod I ) ) ( D ( .s ` ( ( Scalar ` W )
    freeLMod I ) ) N ) ) e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) /\ (
    GodLinearEval ( W , I , A ) ` ( ( Q ( .s ` ( ( Scalar ` W ) freeLMod I ) )
    U ) ( +g ` ( ( Scalar ` W ) freeLMod I ) ) ( D ( .s ` ( ( Scalar ` W )
    freeLMod I ) ) N ) ) ) = ( ( Q ( .s ` W ) ( GodLinearEval ( W , I , A ) `
    U ) ) ( +g ` W ) ( D ( .s ` W ) ( GodLinearEval ( W , I , A ) ` N ) ) ) )
    ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cU cW csca cfv cI
    cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca
    cfv cI cfrlm co cplusg cfv co cW csca cfv cI cfrlm co cbs cfv wcel cQ cU
    cW csca cfv cI cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co cvsca
    cfv co cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cQ
    cU cA cI cW cgd-lineval cfv cW cvsca cfv co cD cN cA cI cW cgd-lineval cfv
    cW cvsca cfv co cW cplusg cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cW csca cfv cI cfrlm co clmod wcel cQ cU cW csca cfv cI
    cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cD cN cW csca
    cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cQ cU cW
    csca cfv cI cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co cvsca cfv
    co cW csca cfv cI cfrlm co cplusg cfv co cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co
    cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv
    cI cfrlm co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cW csca cfv cI cfrlm co clmod wcel cQ cW
    csca cfv cI cfrlm co csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs
    cfv wcel cQ cU cW csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm
    co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cA
    cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI
    cfrlm co clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cQ cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cQ cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cQ cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpl syl cQ cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cU cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cI cfrlm co clmod wcel cD cW csca cfv cI cfrlm co csca cfv cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel cD cN cW csca cfv cI
    cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cD cW csca cfv cbs cfv wcel cD cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cD cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cD cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cN cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpr syl cD cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cN cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc cW csca cfv cI cfrlm co cplusg cfv cW csca cfv cI cfrlm
    co cbs cfv cW csca cfv cI cfrlm co cQ cU cW csca cfv cI cfrlm co cvsca cfv
    co cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs
    cfv eqid cW csca cfv cI cfrlm co cplusg cfv eqid lmodvacl syl3anc cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cU cW csca cfv cI cfrlm co
    cvsca cfv co cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI
    cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cQ cU cW csca cfv cI cfrlm
    co cvsca cfv co cA cI cW cgd-lineval cfv cD cN cW csca cfv cI cfrlm co
    cvsca cfv co cA cI cW cgd-lineval cfv cW cplusg cfv co cQ cU cA cI cW
    cgd-lineval cfv cW cvsca cfv co cD cN cA cI cW cgd-lineval cfv cW cvsca
    cfv co cW cplusg cfv co cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa
    cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW cghm co wcel cQ cU cW csca
    cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cD cN cW
    csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cQ
    cU cW csca cfv cI cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co
    cvsca cfv co cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cQ cU cW csca cfv cI cfrlm co cvsca cfv co cA cI cW cgd-lineval cfv cD
    cN cW csca cfv cI cfrlm co cvsca cfv co cA cI cW cgd-lineval cfv cW cplusg
    cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW cghm co wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI
    cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmghm syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cW csca cfv cI cfrlm co clmod wcel cQ cW csca cfv cI cfrlm
    co csca cfv cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cQ cU cW
    csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cA cI cW cgd-lineval cW csca
    cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm
    co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cQ cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cQ cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cQ cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpl syl cQ cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cU cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cI cfrlm co clmod wcel cD cW csca cfv cI cfrlm co csca cfv cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel cD cN cW csca cfv cI
    cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cD cW csca cfv cbs cfv wcel cD cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cD cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cD cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cN cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpr syl cD cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cN cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc cW csca cfv cI cfrlm co cplusg cfv cW cplusg cfv cW csca
    cfv cI cfrlm co cW cQ cU cW csca cfv cI cfrlm co cvsca cfv co cA cI cW
    cgd-lineval cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm
    co cplusg cfv eqid cW cplusg cfv eqid ghmlin syl3anc cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cU cW csca cfv cI cfrlm co cvsca cfv co
    cA cI cW cgd-lineval cfv cQ cU cA cI cW cgd-lineval cfv cW cvsca cfv co cD
    cN cW csca cfv cI cfrlm co cvsca cfv co cA cI cW cgd-lineval cfv cD cN cA
    cI cW cgd-lineval cfv cW cvsca cfv co cW cplusg cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cA cI cW cgd-lineval cW csca cfv cI cfrlm
    co cW clmhm co wcel cQ cW csca cfv cI cfrlm co csca cfv cbs cfv wcel cU cW
    csca cfv cI cfrlm co cbs cfv wcel cQ cU cW csca cfv cI cfrlm co cvsca cfv
    co cA cI cW cgd-lineval cfv cQ cU cA cI cW cgd-lineval cfv cW cvsca cfv co
    wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co
    cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cQ
    cW csca cfv cI cfrlm co csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cQ cW csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa simpl syl cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel simpl syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cW csca cfv cbs cfv cW csca cfv cI cfrlm co
    csca cfv cbs cfv cQ cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cW csca cfv cI cfrlm co csca cfv cbs cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cW csca cfv cvv wcel cI cvv wcel cW csca cfv cW csca
    cfv cI cfrlm co csca cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    wa wa wa cW csca fvexd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf simp2 syl cW csca cfv cW csca cfv cI cfrlm co cI cvv cvv
    cW csca cfv cI cfrlm co eqid frlmsca syl2anc fveq2d eleq2d mpbid cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa simpr syl cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simpl
    syl cW csca cfv cI cfrlm co csca cfv cbs cfv cW csca cfv cI cfrlm co cW cW
    csca cfv cI cfrlm co cvsca cfv cW cvsca cfv cW csca cfv cI cfrlm co cbs
    cfv cA cI cW cgd-lineval cW csca cfv cI cfrlm co csca cfv cQ cU cW csca
    cfv cI cfrlm co csca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv
    eqid cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co cvsca
    cfv eqid cW cvsca cfv eqid lmhmlin syl3anc cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co
    wcel cD cW csca cfv cI cfrlm co csca cfv cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel cD cN cW csca cfv cI cfrlm co cvsca cfv co cA cI cW
    cgd-lineval cfv cD cN cA cI cW cgd-lineval cfv cW cvsca cfv co wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm
    co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cD cW csca cfv cbs cfv wcel cD cW csca cfv
    cI cfrlm co csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cD cW
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    wa wa wa cW csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cD
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca
    cfv cI cfrlm co csca cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cW csca cfv cvv wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co
    csca cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca
    fvexd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2
    syl cW csca cfv cW csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co
    eqid frlmsca syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa cN cW csca cfv cI cfrlm co cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simpr syl cW csca cfv cI
    cfrlm co csca cfv cbs cfv cW csca cfv cI cfrlm co cW cW csca cfv cI cfrlm
    co cvsca cfv cW cvsca cfv cW csca cfv cI cfrlm co cbs cfv cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co csca cfv cD cN cW csca cfv cI cfrlm co
    csca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co cvsca cfv eqid cW cvsca cfv
    eqid lmhmlin syl3anc oveq12d eqtrd jca
  $.
$}
${
  $( GOD1PRF:216441:217050 $)
  $d u v w x y z $.
  $d u W $.
  $d u I $.
  $d u A $.
  $d u U $.
  $d u N $.
  $d u Q $.
  $d u D $.
  $d u J $.
  $d v W $.
  $d v I $.
  $d v A $.
  $d v U $.
  $d v N $.
  $d v Q $.
  $d v D $.
  $d v J $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w N $.
  $d w Q $.
  $d w D $.
  $d w J $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x Q $.
  $d x D $.
  $d x J $.
  $d y W $.
  $d y I $.
  $d y A $.
  $d y U $.
  $d y N $.
  $d y Q $.
  $d y D $.
  $d y J $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z Q $.
  $d z D $.
  $d z J $.
  gd-combined-coefficient-at-an-index-is-sum-of-two-left-products $p |- ( ( (
    ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( ( Q e. ( Base ` (
    Scalar ` W ) ) /\ D e. ( Base ` ( Scalar ` W ) ) ) /\ ( U e. ( Base ` ( (
    Scalar ` W ) freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod I )
    ) ) ) ) /\ J e. I ) -> ( ( ( Q ( .s ` ( ( Scalar ` W ) freeLMod I ) ) U )
    ( +g ` ( ( Scalar ` W ) freeLMod I ) ) ( D ( .s ` ( ( Scalar ` W )
    freeLMod I ) ) N ) ) ` J ) = ( ( Q ( .r ` ( Scalar ` W ) ) ( U ` J ) ) (
    +g ` ( Scalar ` W ) ) ( D ( .r ` ( Scalar ` W ) ) ( N ` J ) ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cJ cQ
    cU cW csca cfv cI cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co
    cvsca cfv co cW csca cfv cI cfrlm co cplusg cfv co cfv cJ cQ cU cW csca
    cfv cI cfrlm co cvsca cfv co cfv cJ cD cN cW csca cfv cI cfrlm co cvsca
    cfv co cfv cW csca cfv cplusg cfv co cQ cJ cU cfv cW csca cfv cmulr cfv co
    cD cJ cN cfv cW csca cfv cmulr cfv co cW csca cfv cplusg cfv co cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cplusg cfv cW csca cfv cI cfrlm co cplusg cfv
    cW csca cfv cW csca cfv cI cfrlm co cI cJ cvv cvv cQ cU cW csca cfv cI
    cfrlm co cvsca cfv co cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca
    cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW csca fvexd cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    wa wa wa cQ cU cW csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm
    co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ
    cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv
    cI cfrlm co clmod wcel cQ cW csca cfv cI cfrlm co csca cfv cbs cfv wcel cU
    cW csca cfv cI cfrlm co cbs cfv wcel cQ cU cW csca cfv cI cfrlm co cvsca
    cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW
    clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cQ cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cQ cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cQ cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpl syl cQ cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cU cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ
    cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca
    cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cD cN cW
    csca cfv cI cfrlm co cvsca cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cI cfrlm co clmod
    wcel cD cW csca cfv cI cfrlm co csca cfv cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel cD cN cW csca cfv cI cfrlm co cvsca cfv co cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW csca
    cfv cI cfrlm co clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpl cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism syl cW csca cfv cI cfrlm
    co cW cA cI cW cgd-lineval lmhmlmod1 syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa wa cD cW csca cfv cbs cfv wcel cD cW csca cfv cI cfrlm co
    csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cD cW csca cfv cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cQ cW csca cfv cbs
    cfv wcel cD cW csca cfv cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa simpl syl cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs
    cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW
    csca cfv cbs cfv cW csca cfv cI cfrlm co csca cfv cbs cfv cD cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cW csca cfv cI cfrlm co csca
    cfv cbs cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca cfv cvv
    wcel cI cvv wcel cW csca cfv cW csca cfv cI cfrlm co csca cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cW csca fvexd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW
    csca cfv cI cfrlm co cI cvv cvv cW csca cfv cI cfrlm co eqid frlmsca
    syl2anc fveq2d eleq2d mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa cN cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa simpr cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel
    wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel wa simpr syl cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel simpr syl cD cW csca cfv cI cfrlm co cvsca
    cfv cW csca cfv cI cfrlm co csca cfv cW csca cfv cI cfrlm co csca cfv cbs
    cfv cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cN cW csca cfv
    cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co csca cfv eqid cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cI cfrlm co csca cfv cbs cfv eqid
    lmodvscl syl3anc syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ
    cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ
    cI wcel simpr cW csca cfv cplusg cfv eqid cW csca cfv cI cfrlm co cplusg
    cfv eqid frlmvplusgvalc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa
    cJ cI wcel wa cJ cQ cU cW csca cfv cI cfrlm co cvsca cfv co cfv cQ cJ cU
    cfv cW csca cfv cmulr cfv co cJ cD cN cW csca cfv cI cfrlm co cvsca cfv co
    cfv cD cJ cN cfv cW csca cfv cmulr cfv co cW csca cfv cplusg cfv cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cQ cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cvsca cfv cW csca cfv
    cmulr cfv cI cJ cW csca cfv cbs cfv cvv cU cW csca cfv cI cfrlm co cW csca
    cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cbs
    cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cI cvv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cQ cW csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa simpl syl cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel simpl syl syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa simpr syl cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simpl syl syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpr cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cmulr cfv eqid frlmvscaval cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cD cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cvsca cfv cW csca cfv
    cmulr cfv cI cJ cW csca cfv cbs cfv cvv cN cW csca cfv cI cfrlm co cW csca
    cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cbs
    cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cI cvv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW
    csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cD cW csca cfv cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv
    cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cD cW csca cfv cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel wa wa cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv
    wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa simpl syl cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel simpr syl syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca cfv cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel wa wa wa cN cW csca cfv cI cfrlm co cbs cfv wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW csca
    cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel wa wa wa cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel wa cN cW csca cfv cI cfrlm co cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cQ cW csca cfv
    cbs cfv wcel cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel cD cW
    csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel wa wa simpr cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa simpr syl cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simpr syl syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cQ cW csca cfv cbs cfv wcel
    cD cW csca cfv cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cN
    cW csca cfv cI cfrlm co cbs cfv wcel wa wa wa cJ cI wcel simpr cW csca cfv
    cI cfrlm co cvsca cfv eqid cW csca cfv cmulr cfv eqid frlmvscaval oveq12d
    eqtrd
  $.
$}

${
  $( GOD1TEXT:215618:215885 $)
  $d h W $.
  $d h I $.
  $d h A $.
  gd-linear-combination-range-is-least-submodule-containing-family $p |- ( ( W
    e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ran GodLinearEval ( W
    , I , A ) e. ( LSubSp ` W ) /\ ran A C_ ran GodLinearEval ( W , I , A ) /\
    A. h e. ( LSubSp ` W ) ( ran A C_ h -> ran GodLinearEval ( W , I , A ) C_
    h ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval crn
    cW clss cfv wcel cA crn cA cI cW cgd-lineval crn wss cA crn vh cv wss cA
    cI cW cgd-lineval crn vh cv wss wi vh cW clss cfv wral cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm
    co cW clmhm co wcel cA cI cW cgd-lineval crn cW clss cfv wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmrnlss syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA crn cA cI cW cgd-lineval crn wss cA crn cA crn cW clspn
    cfv cfv wss cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cA crn cW cbs cfv wss cA crn cA crn cW clspn cfv cfv wss cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl frnd cA
    crn cW clspn cfv cW cbs cfv cW cW cbs cfv eqid cW clspn cfv eqid lspssid
    syl2anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval crn cA crn cW clspn cfv cfv cA crn cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family sseq2d mpbird cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn vh cv wss cA cI cW
    cgd-lineval crn vh cv wss wi vh cW clss cfv cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vh cv cW clss cfv wcel wa cA crn vh cv wss cA cI cW
    cgd-lineval crn vh cv wss cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a vh cv cW clss cfv wcel wa cA crn vh cv wss wa cA cI cW cgd-lineval crn
    cA crn cW clspn cfv cfv vh cv cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vh cv cW clss cfv wcel wa cA crn vh cv wss wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv
    cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cW clss
    cfv wcel cA crn vh cv wss simpll cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a vh cv cW clss cfv wcel wa cA crn vh cv
    wss wa cW clmod wcel vh cv cW clss cfv wcel cA crn vh cv wss cA crn cW
    clspn cfv cfv vh cv wss cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    vh cv cW clss cfv wcel wa cA crn vh cv wss wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a vh cv cW clss cfv wcel cA crn vh cv wss simpll cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cW clss cfv wcel cA crn vh
    cv wss simplr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cW
    clss cfv wcel wa cA crn vh cv wss simpr cW clss cfv cA crn vh cv cW clspn
    cfv cW cW clss cfv eqid cW clspn cfv eqid lspssp syl3anc eqsstrd ex
    ralrimiva 3jca
  $.
$}
${
  $( GOD1TEXT:233594:233879 $)
  $d h W $.
  $d h I $.
  $d h A $.
  gd-finitely-supported-linear-combination-range-is-least-submodule $p |- ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ran GodLinearEval (
    W , I , A ) e. ( LSubSp ` W ) /\ ran A C_ ran GodLinearEval ( W , I , A )
    /\ A. h e. ( LSubSp ` W ) ( ran A C_ h -> ran GodLinearEval ( W , I , A )
    C_ h ) ) ) $=
    cA vh cI cW
    gd-linear-combination-range-is-least-submodule-containing-family
  $.
$}

${
  $( GOD1TEXT:213150:213217 $)
  $d i q r w x z a b $.
  $d i W $.
  $d i I $.
  $d i A $.
  $d i U $.
  $d q W $.
  $d q I $.
  $d q A $.
  $d q U $.
  $d r W $.
  $d r I $.
  $d r A $.
  $d r U $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d a W $.
  $d a I $.
  $d a A $.
  $d a U $.
  $d b W $.
  $d b I $.
  $d b A $.
  $d b U $.
  gd-right-linear-combination-sums-vectors-scaled-on-the-right $p |- ( ( (
    GodRightModule ( W ) /\ I e. Fin /\ A : I --> ( Base ` W ) ) /\ U e. ( (
    Base ` ( Scalar ` W ) ) ^m I ) ) -> ( GodLinearEval ( GodModuleFlip ( W )
    , I , A ) ` U ) = ( W gsum ( i e. I |-> ( ( A ` i ) ( .s ` W ) ( U ` i ) )
    ) ) ) $=
    cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cU cA cI cW cgd-module-flip cgd-lineval cfv cW
    cgd-module-flip vi cI vi cv cA cfv vi cv cU cfv cW cvsca cfv co cmpt cgsu
    co cW vi cI vi cv cA cfv vi cv cU cfv cW cvsca cfv co cmpt cgsu co cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cU cA cI cW cgd-module-flip cgd-lineval cfv cW
    cgd-module-flip cU cA cW cgd-module-flip cvsca cfv cof co cgsu co cW
    cgd-module-flip vi cI vi cv cA cfv vi cv cU cfv cW cvsca cfv co cmpt cgsu
    co cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv
    cI cmap co wcel wa cU cW cgd-module-flip csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-module-flip cgd-lineval cfv cW cgd-module-flip cU cA cW
    cgd-module-flip cvsca cfv cof co cgsu co wceq cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cU cW csca
    cfv cbs cfv cI cmap co cW cgd-module-flip csca cfv cI cfrlm co cbs cfv cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel simpr cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cbs cfv cI cmap co wcel wa cW csca cfv cbs cfv cI cmap co cW
    cgd-module-flip csca cfv cbs cfv cI cmap co cW cgd-module-flip csca cfv cI
    cfrlm co cbs cfv cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cbs cfv cI cmap co wcel wa cW csca cfv cbs cfv cW cgd-module-flip
    csca cfv cbs cfv cI cmap cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cbs cfv cI cmap co wcel wa cW cvv wcel cW csca cfv cbs cfv
    cW cgd-module-flip csca cfv cbs cfv wceq cW wgd-rmod cI cfn wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cW cabl wcel cW
    cvv wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel wa cW cabl wcel cW csca cfv crg wcel vw cv vr cv
    cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW
    cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a cW cabl
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa cW wgd-rmod cW cabl wcel cW csca cfv crg wcel vw cv
    vr cv cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv
    cW cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cW
    wgd-rmod cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    simp1 syl cW wgd-rmod cW cabl wcel cW csca cfv crg wcel vw cv vr cv cW
    cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW cvsca
    cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca cfv co vw
    cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg cfv co wceq
    w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr cv vq cv cW
    csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv cur cfv cW
    cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv wral vr cW
    csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a vx vw cW vr vq
    df-gd-right-module biimpi syl cW cabl wcel cW csca cfv crg wcel vw cv vr
    cv cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW
    cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral simp1 syl cW
    cabl elex syl cW cvv wcel cW csca cfv cbs cfv cW csca cfv coppr cfv cbs
    cfv cW cgd-module-flip csca cfv cbs cfv cW csca cfv cbs cfv cW csca cfv
    coppr cfv cbs cfv wceq cW cvv wcel cW csca cfv cbs cfv cW csca cfv cW csca
    cfv coppr cfv cW csca cfv coppr cfv eqid cW csca cfv cbs cfv eqid opprbas
    a1i cW cvv wcel cW csca cfv coppr cfv cW cgd-module-flip csca cfv cbs cW
    cvv wcel cW csca cfv coppr cfv cW cnx csca cfv cW csca cfv coppr cfv cop
    csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co csca cfv cW
    cgd-module-flip csca cfv cW cvv wcel cW csca cfv coppr cfv cW cnx csca cfv
    cW csca cfv coppr cfv cop csts co csca cfv cW cnx csca cfv cW csca cfv
    coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co csca
    cfv cW cvv wcel cW cvv wcel cW csca cfv coppr cfv cvv wcel cW csca cfv
    coppr cfv cW cnx csca cfv cW csca cfv coppr cfv cop csts co csca cfv wceq
    cW cvv wcel id cW csca cfv coppr cfv cvv wcel cW cvv wcel cW csca cfv
    coppr fvex a1i cvv cW csca cfv coppr cfv csca cvv cW scaid setsid syl2anc
    cW cvsca cfv ctpos cnx cvsca cfv csca cW cnx csca cfv cW csca cfv coppr
    cfv cop csts co scaid cnx cvsca cfv cnx csca cfv vscandxnscandx necomi
    setsnid eqtrdi cW cgd-module-flip cW cnx csca cfv cW csca cfv coppr cfv
    cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co csca cW
    df-gd-module-flip fveq2i eqtr4di fveq2d eqtrd syl oveq1d cW wgd-rmod cI
    cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa
    cI cfn wcel cW cgd-module-flip csca cfv cbs cfv cI cmap co cW
    cgd-module-flip csca cfv cI cfrlm co cbs cfv wceq cW wgd-rmod cI cfn wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW wgd-rmod cI
    cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel
    simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf simp2 syl cI cW
    cgd-module-flip
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqtrd
    eleqtrd cA cU cI cW cgd-module-flip
    gd-linear-evaluation-value-is-sum-of-scalar-multiples syl cW wgd-rmod cI
    cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa
    cU cA cW cgd-module-flip cvsca cfv cof co vi cI vi cv cA cfv vi cv cU cfv
    cW cvsca cfv co cmpt cW cgd-module-flip cgsu cW wgd-rmod cI cfn wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cU cA cW
    cgd-module-flip cvsca cfv cof co vi cI vi cv cU cfv vi cv cA cfv cW
    cgd-module-flip cvsca cfv co cmpt vi cI vi cv cA cfv vi cv cU cfv cW cvsca
    cfv co cmpt cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel wa vi cI cI vi cv cU cfv vi cv cA cfv cW
    cgd-module-flip cvsca cfv cI cU cA cvv cvv cW wgd-rmod cI cfn wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cI cW csca cfv
    cbs cfv cU wf cU cI wfn cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cbs cfv cI cmap co wcel wa cU cW csca cfv cbs cfv cI cmap co
    wcel cI cW csca cfv cbs cfv cU wf cW wgd-rmod cI cfn wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cbs cfv cI cmap co wcel simpr cU cW csca cfv cbs cfv
    cI elmapi syl cI cW csca cfv cbs cfv cU ffn syl cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cI cW cbs
    cfv cA wf cA cI wfn cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cbs cfv cI cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv
    cA wf w3a cI cW cbs cfv cA wf cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cbs cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel
    cI cW cbs cfv cA wf simp3 syl cI cW cbs cfv cA ffn syl cW wgd-rmod cI cfn
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cI
    cfn wcel cI cvv wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cbs cfv cI cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv
    cA wf w3a cI cfn wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cbs cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW
    cbs cfv cA wf simp2 syl cI cfn elex syl cW wgd-rmod cI cfn wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cI cfn wcel cI cvv
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cI
    cfn wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    simp2 syl cI cfn elex syl cI inidm cW wgd-rmod cI cfn wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa vi cv cI wcel wa vi cv
    cU cfv eqidd cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa vi cv cI wcel wa vi cv cA cfv eqidd offval
    cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa vi cI vi cv cU cfv vi cv cA cfv cW cgd-module-flip cvsca
    cfv co vi cv cA cfv vi cv cU cfv cW cvsca cfv co vi cv cU cfv vi cv cA cfv
    cW cgd-module-flip cvsca cfv co vi cv cA cfv vi cv cU cfv cW cvsca cfv co
    wceq cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa vi cv cI wcel wa cW vi cv cU cfv vi cv cA cfv
    gd-switching-module-side-transposes-scalar-action a1i mpteq2dva eqtrd
    oveq2d eqtrd cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa vi cI vi cv cA cfv vi cv cU cfv cW cvsca
    cfv co cmpt cW cgd-module-flip cW cvv cvv cvv cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cU cA cW
    cgd-module-flip cvsca cfv cof co vi cI vi cv cA cfv vi cv cU cfv cW cvsca
    cfv co cmpt cvv cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa cU cA cW cgd-module-flip cvsca cfv cof co
    vi cI vi cv cU cfv vi cv cA cfv cW cgd-module-flip cvsca cfv co cmpt vi cI
    vi cv cA cfv vi cv cU cfv cW cvsca cfv co cmpt cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa vi cI cI vi
    cv cU cfv vi cv cA cfv cW cgd-module-flip cvsca cfv cI cU cA cvv cvv cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cI cW csca cfv cbs cfv cU wf cU cI wfn cW wgd-rmod cI cfn
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cU
    cW csca cfv cbs cfv cI cmap co wcel cI cW csca cfv cbs cfv cU wf cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel simpr cU cW csca cfv cbs cfv cI elmapi syl cI cW csca cfv cbs
    cfv cU ffn syl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa cI cW cbs cfv cA wf cA cI wfn cW wgd-rmod
    cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel
    wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf simp3 syl
    cI cW cbs cfv cA ffn syl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cbs cfv cI cmap co wcel wa cI cfn wcel cI cvv wcel cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    simp2 syl cI cfn elex syl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cbs cfv cI cmap co wcel wa cI cfn wcel cI cvv wcel cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    simp2 syl cI cfn elex syl cI inidm cW wgd-rmod cI cfn wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa vi cv cI wcel wa vi cv
    cU cfv eqidd cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa vi cv cI wcel wa vi cv cA cfv eqidd offval
    cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa vi cI vi cv cU cfv vi cv cA cfv cW cgd-module-flip cvsca
    cfv co vi cv cA cfv vi cv cU cfv cW cvsca cfv co vi cv cU cfv vi cv cA cfv
    cW cgd-module-flip cvsca cfv co vi cv cA cfv vi cv cU cfv cW cvsca cfv co
    wceq cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa vi cv cI wcel wa cW vi cv cU cfv vi cv cA cfv
    gd-switching-module-side-transposes-scalar-action a1i mpteq2dva eqtrd cU
    cA cW cgd-module-flip cvsca cfv cof co cvv wcel cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cU cA cW
    cgd-module-flip cvsca cfv cof ovex a1i eqeltrrd cW cgd-module-flip cvv
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa cW cgd-module-flip cvv wcel cW cnx csca cfv cW csca
    cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co cvv
    wcel cW cnx csca cfv cW csca cfv coppr cfv cop csts co cnx cvsca cfv cW
    cvsca cfv ctpos cop csts ovex cW cgd-module-flip cW cnx csca cfv cW csca
    cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co cvv
    cW df-gd-module-flip eleq1i mpbir a1i cW wgd-rmod cI cfn wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cW cabl wcel cW
    cvv wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel wa cW cabl wcel cW csca cfv crg wcel vw cv vr cv
    cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW
    cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a cW cabl
    wcel cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs
    cfv cI cmap co wcel wa cW wgd-rmod cW cabl wcel cW csca cfv crg wcel vw cv
    vr cv cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv
    cW cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a cW
    wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI
    cmap co wcel wa cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cW
    wgd-rmod cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cbs cfv cI cmap co wcel simpl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf
    simp1 syl cW wgd-rmod cW cabl wcel cW csca cfv crg wcel vw cv vr cv cW
    cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW cvsca
    cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca cfv co vw
    cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg cfv co wceq
    w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr cv vq cv cW
    csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv cur cfv cW
    cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv wral vr cW
    csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral w3a vx vw cW vr vq
    df-gd-right-module biimpi syl cW cabl wcel cW csca cfv crg wcel vw cv vr
    cv cW cvsca cfv co cW cbs cfv wcel vw cv vx cv cW cplusg cfv co vr cv cW
    cvsca cfv co vw cv vr cv cW cvsca cfv co vx cv vr cv cW cvsca cfv co cW
    cplusg cfv co wceq vw cv vq cv vr cv cW csca cfv cplusg cfv co cW cvsca
    cfv co vw cv vq cv cW cvsca cfv co vw cv vr cv cW cvsca cfv co cW cplusg
    cfv co wceq w3a vw cv vr cv cW cvsca cfv co vq cv cW cvsca cfv co vw cv vr
    cv vq cv cW csca cfv cmulr cfv co cW cvsca cfv co wceq vw cv cW csca cfv
    cur cfv cW cvsca cfv co vw cv wceq wa wa vw cW cbs cfv wral vx cW cbs cfv
    wral vr cW csca cfv cbs cfv wral vq cW csca cfv cbs cfv wral simp1 syl cW
    cabl elex syl cW wgd-rmod cI cfn wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cbs cfv cI cmap co wcel wa cW cbs cfv cW cgd-module-flip cbs cfv cW
    cbs cfv cW cgd-module-flip cbs cfv wceq cW wgd-rmod cI cfn wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cW cbs cfv cW cnx
    csca cfv cW csca cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv
    ctpos cop csts co cbs cfv cW cgd-module-flip cbs cfv cW cbs cfv cW cnx
    csca cfv cW csca cfv coppr cfv cop csts co cbs cfv cW cnx csca cfv cW csca
    cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co cbs
    cfv cW csca cfv coppr cfv cnx csca cfv cbs cW baseid cnx csca cfv cnx cbs
    cfv scandxnbasendx necomi setsnid cW cvsca cfv ctpos cnx cvsca cfv cbs cW
    cnx csca cfv cW csca cfv coppr cfv cop csts co baseid cnx cvsca cfv cnx
    cbs cfv vscandxnbasendx necomi setsnid eqtri cW cgd-module-flip cW cnx
    csca cfv cW csca cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv
    ctpos cop csts co cbs cW df-gd-module-flip fveq2i eqtr4i a1i eqcomd cW
    cgd-module-flip cplusg cfv cW cplusg cfv wceq cW wgd-rmod cI cfn wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cbs cfv cI cmap co wcel wa cW cplusg
    cfv cW cgd-module-flip cplusg cfv cW cplusg cfv cW cnx csca cfv cW csca
    cfv coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co
    cplusg cfv cW cgd-module-flip cplusg cfv cW cplusg cfv cW cnx csca cfv cW
    csca cfv coppr cfv cop csts co cplusg cfv cW cnx csca cfv cW csca cfv
    coppr cfv cop csts co cnx cvsca cfv cW cvsca cfv ctpos cop csts co cplusg
    cfv cW csca cfv coppr cfv cnx csca cfv cplusg cW plusgid cnx csca cfv cnx
    cplusg cfv scandxnplusgndx necomi setsnid cW cvsca cfv ctpos cnx cvsca cfv
    cplusg cW cnx csca cfv cW csca cfv coppr cfv cop csts co plusgid cnx cvsca
    cfv cnx cplusg cfv vscandxnplusgndx necomi setsnid eqtri cW
    cgd-module-flip cW cnx csca cfv cW csca cfv coppr cfv cop csts co cnx
    cvsca cfv cW cvsca cfv ctpos cop csts co cplusg cW df-gd-module-flip
    fveq2i eqtr4i eqcomi a1i gsumpropd eqtrd
  $.
$}

${
  $( GOD1TEXT:217616:217989 $)
  $d b W $.
  $d b U $.
  gd-submodule-is-finitely-generated-iff-it-is-spanned-by-finite-subset $p |-
    ( ( W e. LMod /\ U e. ( LSubSp ` W ) ) -> ( ( W |`s U ) e. LFinGen <-> E.
    b e. ~P U ( b e. Fin /\ ( ( LSpan ` W ) ` b ) = U ) ) ) $=
    cW clss cfv cU cW clspn cfv cW cW cU cress co vb cW cU cress co eqid cW
    clss cfv eqid cW clspn cfv eqid islssfg
  $.
$}
${
  $( GOD1TEXT:217989:218245 $)
  $d a b $.
  $d a W $.
  $d b W $.
  gd-module-is-finitely-generated-iff-carrier-is-span-of-finite-subset $p |- (
    W e. LMod -> ( W e. LFinGen <-> E. b e. ~P ( Base ` W ) ( b e. Fin /\ ( (
    LSpan ` W ) ` b ) = ( Base ` W ) ) ) ) $=
    cW cbs cfv cW clspn cfv cW vb cW cbs cfv eqid cW clspn cfv eqid islmodfg
  $.
$}
${
  $( GOD1TEXT:218245:218373 $)
  $d a b $.
  $d a W $.
  $d b W $.
  gd-finite-dimensional-vector-space-has-finite-spanning-set-over-division-ring
    $p |- ( W e. ( LVec i^i LFinGen ) <-> ( W e. LMod /\ ( Scalar ` W ) e.
    DivRing /\ E. b e. ~P ( Base ` W ) ( b e. Fin /\ ( ( LSpan ` W ) ` b ) = (
    Base ` W ) ) ) ) $=
    cW clvec clfig cin wcel cW clvec wcel cW clfig wcel wa cW clmod wcel cW
    csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa
    vb cW cbs cfv cpw wrex w3a cW clvec clfig elin cW clvec wcel cW clfig wcel
    wa cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv
    cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clvec wcel cW clfig
    wcel wa cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn
    cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex cW clvec wcel cW clfig
    wcel wa cW clvec wcel cW clmod wcel cW clvec wcel cW clfig wcel simpl cW
    lveclmod syl cW clvec wcel cW clfig wcel wa cW clmod wcel cW csca cfv cdr
    wcel wa cW csca cfv cdr wcel cW clvec wcel cW clfig wcel wa cW clvec wcel
    cW clmod wcel cW csca cfv cdr wcel wa cW clvec wcel cW clfig wcel simpl cW
    clvec wcel cW clmod wcel cW csca cfv cdr wcel wa cW csca cfv cW cW csca
    cfv eqid islvec biimpi syl cW clmod wcel cW csca cfv cdr wcel simpr syl cW
    clvec wcel cW clfig wcel wa cW clfig wcel vb cv cfn wcel vb cv cW clspn
    cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex cW clvec wcel cW clfig
    wcel simpr cW clvec wcel cW clfig wcel wa cW clmod wcel cW clfig wcel vb
    cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw
    wrex wb cW clvec wcel cW clfig wcel wa cW clvec wcel cW clmod wcel cW
    clvec wcel cW clfig wcel simpl cW lveclmod syl cW cbs cfv cW clspn cfv cW
    vb cW cbs cfv eqid cW clspn cfv eqid islmodfg syl mpbid 3jca cW clmod wcel
    cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq
    wa vb cW cbs cfv cpw wrex w3a cW clvec wcel cW clfig wcel cW clmod wcel cW
    csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa
    vb cW cbs cfv cpw wrex w3a cW clmod wcel cW csca cfv cdr wcel wa cW clvec
    wcel cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv
    cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod wcel cW csca
    cfv cdr wcel cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW
    clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod wcel
    cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq
    wa vb cW cbs cfv cpw wrex w3a cW clmod wcel cW clmod wcel cW csca cfv cdr
    wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs
    cfv cpw wrex w3a id cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb
    cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex simp1 syl cW
    clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW
    cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod wcel cW csca cfv cdr
    wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs
    cfv cpw wrex w3a cW csca cfv cdr wcel cW clmod wcel cW csca cfv cdr wcel
    vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw
    wrex w3a id cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW
    clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex simp2 syl jca cW
    clvec wcel cW clmod wcel cW csca cfv cdr wcel wa cW csca cfv cW cW csca
    cfv eqid islvec biimpri syl cW clmod wcel cW csca cfv cdr wcel vb cv cfn
    wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a
    cW clfig wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb
    cW cbs cfv cpw wrex cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb
    cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod
    wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv
    wceq wa vb cW cbs cfv cpw wrex w3a vb cv cfn wcel vb cv cW clspn cfv cfv
    cW cbs cfv wceq wa vb cW cbs cfv cpw wrex cW clmod wcel cW csca cfv cdr
    wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs
    cfv cpw wrex w3a id cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb
    cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex simp3 syl cW
    clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW
    cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod wcel cW clfig wcel vb
    cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw
    wrex wb cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn
    cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex w3a cW clmod wcel cW
    csca cfv cdr wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa
    vb cW cbs cfv cpw wrex w3a cW clmod wcel cW clmod wcel cW csca cfv cdr
    wcel vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs
    cfv cpw wrex w3a id cW clmod wcel cW csca cfv cdr wcel vb cv cfn wcel vb
    cv cW clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex simp1 syl cW
    cbs cfv cW clspn cfv cW vb cW cbs cfv eqid cW clspn cfv eqid islmodfg syl
    mpbird jca impbii bitri
  $.
$}
${
  $( GOD1TEXT:217989:218245 $)
  $d t z $.
  $d t W $.
  $d t I $.
  $d t A $.
  $d z W $.
  $d z I $.
  $d z A $.
  gd-finite-family-generates-exactly-when-every-vector-has-coefficient-tuple
    $p |- ( ( W e. LMod /\ I e. Fin /\ A : I --> ( Base ` W ) ) -> ( ( Base `
    W ) = ( ( LSpan ` W ) ` ran A ) <-> A. t e. ( Base ` W ) E. z e. ( ( Base
    ` ( Scalar ` W ) ) ^m I ) t = ( W gsum ( z oF ( .s ` W ) A ) ) ) ) $=
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW
    clspn cfv cfv wceq vt cv cA crn cW clspn cfv cfv wcel vt cW cbs cfv wral
    vt cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cbs cfv
    cI cmap co wrex vt cW cbs cfv wral cW clmod wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW
    clspn cfv cfv wss vt cv cA crn cW clspn cfv cfv wcel vt cW cbs cfv wral cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn
    cfv cfv wceq cW cbs cfv cA crn cW clspn cfv cfv wss cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wceq cW
    cbs cfv cA crn cW clspn cfv cfv wss cA crn cW clspn cfv cfv cW cbs cfv wss
    wa wi cW cbs cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW clspn
    cfv cfv wss wi cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs
    cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW clspn cfv cfv wss cA
    crn cW clspn cfv cfv cW cbs cfv wss wa cW cbs cfv cA crn cW clspn cfv cfv
    wceq cW cbs cfv cA crn cW clspn cfv cfv wss cA crn cW clspn cfv cfv cW cbs
    cfv wss wa wb cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv
    cA crn cW clspn cfv cfv eqss a1i biimpd cW cbs cfv cA crn cW clspn cfv cfv
    wss cA crn cW clspn cfv cfv cW cbs cfv wss wa cW cbs cfv cA crn cW clspn
    cfv cfv wss cW cbs cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW
    clspn cfv cfv wss cA crn cW clspn cfv cfv cW cbs cfv wss simpl imim2i syl
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW
    clspn cfv cfv wss cW cbs cfv cA crn cW clspn cfv cfv wceq cW clmod wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wss wa
    cW cbs cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW clspn cfv cfv
    wss cA crn cW clspn cfv cfv cW cbs cfv wss wa cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wss wa cW cbs cfv
    cA crn cW clspn cfv cfv wss cA crn cW clspn cfv cfv cW cbs cfv wss cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn
    cfv cfv wss simpr cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs
    cfv cA crn cW clspn cfv cfv wss wa cW clmod wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wss cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wss simpl cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cA crn cW cbs
    cfv wss cA crn cW clspn cfv cfv cW cbs cfv wss cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a
    cW clmod wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI
    cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl frnd cA crn cW clspn
    cfv cW cbs cfv cW cW cbs cfv eqid cW clspn cfv eqid lspssv syl2anc syl jca
    cW cbs cfv cA crn cW clspn cfv cfv wceq cW cbs cfv cA crn cW clspn cfv cfv
    wss cA crn cW clspn cfv cfv cW cbs cfv wss wa wb cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cW cbs cfv cA crn cW clspn cfv cfv wss wa cW cbs
    cfv cA crn cW clspn cfv cfv eqss a1i mpbird ex impbid cW cbs cfv cA crn cW
    clspn cfv cfv wss vt cv cA crn cW clspn cfv cfv wcel vt cW cbs cfv wral wb
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vt cW cbs cfv cA crn cW
    clspn cfv cfv dfss3 a1i bitrd cW clmod wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a vt cv cA crn cW clspn cfv cfv wcel vt cv cW vz cv cA cW cvsca cfv
    cof co cgsu co wceq vz cW csca cfv cbs cfv cI cmap co wrex vt cW cbs cfv
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vt cv cA cI cima cW
    clspn cfv cfv wcel vt cv cA crn cW clspn cfv cfv wcel vt cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq vz cW csca cfv cbs cfv cI cmap co wrex cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cA cI cima cW clspn cfv cfv
    cA crn cW clspn cfv cfv vt cv cW clmod wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a cA cI cima cA crn cW clspn cfv cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cA cI wfn cA cI cima cA crn wceq cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cA cI wfn cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a
    id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl cI cW cbs cfv
    cA ffn syl cI cA fnima syl fveq2d eleq2d vz cA cI cW vt cv
    gd-finite-linear-combination-characterizes-membership-in-span bitr3d
    ralbidv bitrd
  $.
$}
${
  $( GOD1TEXT:217208:217575 $)
  gd-integer-linear-combinations-form-subgroup-generated-by-family $p |- ( ( G
    e. Abel /\ I e. Fin /\ A : I --> ( Base ` G ) ) -> ran GodLinearEval ( (
    ZMod ` G ) , I , A ) = ( ( mrCls ` ( SubGrp ` G ) ) ` ran A ) ) $=
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cA cI cG czlm cfv
    cgd-lineval crn cA crn cG czlm cfv clspn cfv cfv cA crn cG csubg cfv cmrc
    cfv cfv cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG czlm cfv clmod
    wcel cI cvv wcel cI cG czlm cfv cbs cfv cA wf w3a cA cI cG czlm cfv
    cgd-lineval crn cA crn cG czlm cfv clspn cfv cfv wceq cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG czlm cfv clmod wcel cI cvv wcel cI cG czlm
    cfv cbs cfv cA wf cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cG czlm cfv clmod wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf simp1 syl cG cabl wcel cG czlm cfv clmod wcel cG cG czlm cfv
    cG czlm cfv eqid zlmlmod biimpi syl cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cI cfn wcel cI cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cfn wcel cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf simp2 syl cI cfn elex syl cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cI cG cbs cfv cA wf cI cG czlm cfv cbs cfv cA wf cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cI cG cbs cfv cA wf cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp3
    syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cG czlm
    cfv cbs cfv cA cI cG cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG
    cbs cfv eqid zlmbas a1i feq3d mpbid 3jca cA cI cG czlm cfv
    gd-range-of-linear-evaluation-is-span-of-the-family syl cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cA crn cG cbs cfv wss cA crn
    cG czlm cfv clspn cfv cfv cA crn cG csubg cfv cmrc cfv cfv wceq cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cabl wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp1 syl cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cG cbs cfv cA cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cI cG cbs cfv cA wf cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp3 syl frnd cA crn
    cG gd-integer-span-is-generated-subgroup syl2anc eqtrd
  $.
$}

${
  $( GOD1TEXT:219482:219806 $)
  gd-linear-combinations-in-regular-module-form-generated-left-ideal $p |- ( (
    W e. Ring /\ I e. Fin /\ A : I --> ( Base ` W ) ) -> ran GodLinearEval ( (
    ringLMod ` W ) , I , A ) = ( ( RSpan ` W ) ` ran A ) ) $=
    cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cA cI cW crglmod cfv
    cgd-lineval crn cA crn cW crglmod cfv clspn cfv cfv cA crn cW crsp cfv cfv
    cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crglmod cfv clmod wcel
    cI cvv wcel cI cW crglmod cfv cbs cfv cA wf w3a cA cI cW crglmod cfv
    cgd-lineval crn cA crn cW crglmod cfv clspn cfv cfv wceq cW crg wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW crglmod cfv clmod wcel cI cvv wcel cI
    cW crglmod cfv cbs cfv cA wf cW crg wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW crg wcel cW crglmod cfv clmod wcel cW crg wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg
    wcel cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf simp1 syl cW rlmlmod syl cW crg wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cI cfn wcel cI cvv wcel cW crg wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI
    cfn wcel cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW crg wcel cI
    cfn wcel cI cW cbs cfv cA wf simp2 syl cI cfn elex syl cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cI cW crglmod cfv cbs cfv
    cA wf cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW crg wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a id cW crg wcel cI cfn wcel cI cW cbs cfv cA wf
    simp3 syl cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cbs cfv cW
    crglmod cfv cbs cfv cA cI cW cbs cfv cW crglmod cfv cbs cfv wceq cW crg
    wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW rlmbas a1i feq3d mpbid 3jca cA
    cI cW crglmod cfv gd-range-of-linear-evaluation-is-span-of-the-family syl
    cA crn cW crsp cfv cW crglmod cfv clspn cfv cW rspval fveq1i eqtr4di
  $.
$}
${
  $( GOD1TEXT:219482:219806 $)
  $d f g x $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  gd-generated-left-ideal-combination-uses-left-ring-multiplication $p |- ( (
    ( W e. Ring /\ I e. Fin /\ A : I --> ( Base ` W ) ) /\ U e. ( ( Base ` W )
    ^m I ) ) -> ( GodLinearEval ( ( ringLMod ` W ) , I , A ) ` U ) = ( W gsum
    ( U oF ( .r ` W ) A ) ) ) $=
    cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co
    wcel wa cU cA cI cW crglmod cfv cgd-lineval cfv cW crglmod cfv cU cA cW
    cmulr cfv cof co cgsu co cW cU cA cW cmulr cfv cof co cgsu co cW crg wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cU cA
    cI cW crglmod cfv cgd-lineval cfv cW crglmod cfv cU cA cW crglmod cfv
    cvsca cfv cof co cgsu co cW crglmod cfv cU cA cW cmulr cfv cof co cgsu co
    cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co
    wcel wa cU cW crglmod cfv csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    crglmod cfv cgd-lineval cfv cW crglmod cfv cU cA cW crglmod cfv cvsca cfv
    cof co cgsu co wceq cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW
    cbs cfv cI cmap co wcel wa cU cW cbs cfv cI cmap co cW crglmod cfv csca
    cfv cI cfrlm co cbs cfv cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU
    cW cbs cfv cI cmap co wcel simpr cW crg wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a cU cW cbs cfv cI cmap co wcel wa cW crg wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cW cbs cfv cI cmap co cW crglmod cfv csca cfv cI cfrlm co
    cbs cfv wceq cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv
    cI cmap co wcel simpl cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW
    cbs cfv cI cmap co cW crglmod cfv csca cfv cbs cfv cI cmap co cW crglmod
    cfv csca cfv cI cfrlm co cbs cfv cW crg wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a cW cbs cfv cW crglmod cfv csca cfv cbs cfv cI cmap cW crg wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW cW crglmod cfv csca cfv cbs cW crg
    wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cvv wcel cW cW crglmod cfv
    csca cfv wceq cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel
    cW cvv wcel cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel cW crg wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a id cW crg wcel cI cfn wcel cI cW cbs cfv cA wf simp1 syl
    cW crg elex syl cW cvv rlmsca syl fveq2d oveq1d cW crg wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cI cfn wcel cW crglmod cfv csca cfv cbs cfv cI cmap
    co cW crglmod cfv csca cfv cI cfrlm co cbs cfv wceq cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW crg wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cfn wcel cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW crg
    wcel cI cfn wcel cI cW cbs cfv cA wf simp2 syl cI cW crglmod cfv
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqtrd
    syl eleqtrd cA cU cI cW crglmod cfv
    gd-linear-evaluation-value-is-sum-of-scalar-multiples syl cW crg wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW
    crglmod cfv cU cA cW cmulr cfv cof co cgsu co cW crglmod cfv cU cA cW
    crglmod cfv cvsca cfv cof co cgsu co cW crg wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cU cW cbs cfv cI cmap co wcel wa cU cA cW cmulr cfv cof co cU cA
    cW crglmod cfv cvsca cfv cof co cW crglmod cfv cgsu cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW cmulr cfv
    cof cW crglmod cfv cvsca cfv cof cU cA cW crg wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW cmulr cfv cW crglmod cfv
    cvsca cfv cW cmulr cfv cW crglmod cfv cvsca cfv wceq cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW rlmvsca
    a1i ofeqd oveqd oveq2d eqcomd eqtrd cW crg wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cU cW cbs cfv cI cmap co wcel wa cU cA cW cmulr cfv cof co cW
    crglmod cfv cW cvv cvv cvv cU cA cW cmulr cfv cof co cvv wcel cW crg wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cU cA
    cW cmulr cfv cof ovex a1i cW crglmod cfv cvv wcel cW crg wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW crglmod fvex
    a1i cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap
    co wcel wa cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW cvv wcel cW
    crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel
    simpl cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel cW cvv
    wcel cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW crg wcel cW crg wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a id cW crg wcel cI cfn wcel cI cW cbs cfv cA wf simp1 syl cW
    crg elex syl syl cW crglmod cfv cbs cfv cW cbs cfv wceq cW crg wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cU cW cbs cfv cI cmap co wcel wa cW cbs cfv
    cW crglmod cfv cbs cfv cW rlmbas eqcomi a1i cW crglmod cfv cplusg cfv cW
    cplusg cfv wceq cW crg wcel cI cfn wcel cI cW cbs cfv cA wf w3a cU cW cbs
    cfv cI cmap co wcel wa cW cplusg cfv cW crglmod cfv cplusg cfv cW rlmplusg
    eqcomi a1i gsumpropd eqtrd
  $.
$}

${
  $( GOD1TEXT:233127:233594 $)
  gd-finitely-supported-coefficients-give-finitely-supported-vector-terms $p
    |- ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base `
    ( ( Scalar ` W ) freeLMod I ) ) ) -> ( ( U oF ( .s ` W ) A ) : I --> (
    Base ` W ) /\ ( U oF ( .s ` W ) A ) finSupp ( 0g ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel wa cI cW cbs cfv cU cA cW cvsca cfv cof co wf cU cA cW
    cvsca cfv cof co cW c0g cfv cfsupp wbr cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cW cbs cfv cW
    cvsca cfv cW csca cfv cU cA cI cW csca cfv cbs cfv cvv cW cW csca cfv eqid
    cW csca cfv cbs cfv eqid cW cvsca cfv eqid cW cbs cfv eqid cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel wa cI cvv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel cI cW csca cfv cbs cfv cU wf cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel simpr cW csca cfv cI cfrlm co cbs cfv cW csca
    cfv cW csca cfv cI cfrlm co cI cW csca cfv cbs cfv cvv cU cW csca cfv cI
    cfrlm co eqid cW csca cfv cbs cfv eqid cW csca cfv cI cfrlm co cbs cfv
    eqid frlmbasf syl2anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl syl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI
    cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp2 syl syl lcomf cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cW cbs cfv
    cW cvsca cfv cW csca cfv cU cA cI cW csca cfv cbs cfv cvv cW cW csca cfv
    c0g cfv cW c0g cfv cW csca cfv eqid cW csca cfv cbs cfv eqid cW cvsca cfv
    eqid cW cbs cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    wa cI cvv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cI cW csca cfv cbs
    cfv cU wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel simpr cW csca
    cfv cI cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cI cW csca cfv
    cbs cfv cvv cU cW csca cfv cI cfrlm co eqid cW csca cfv cbs cfv eqid cW
    csca cfv cI cfrlm co cbs cfv eqid frlmbasf syl2anc cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp3 syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl
    syl cW c0g cfv eqid cW csca cfv c0g cfv eqid cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel wa cI cvv
    wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cU cW csca cfv c0g cfv cfsupp
    wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel simpr cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cI cvv cU cW csca cfv
    c0g cfv cW csca cfv cI cfrlm co eqid cW csca cfv c0g cfv eqid cW csca cfv
    cI cfrlm co cbs cfv eqid frlmbasfsupp syl2anc lcomfsupp jca
  $.
$}

${
  $( GOD1TEXT:220406:220954 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-independent-family-has-injective-coefficient-evaluation $p |- ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( A LIndF W <->
    GodLinearEval ( W , I , A ) : ( Base ` ( ( Scalar ` W ) freeLMod I ) )
    -1-1-> ( Base ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vz cA cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW cvsca cfv cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cI cvv cW csca cfv cI cfrlm co eqid cW
    csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW cvsca cfv eqid vz cA
    cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv eqidd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp3 syl islindf5
  $.
$}
${
  $( GOD1TEXT:220406:220954 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-independent-family-has-only-the-zero-coefficient-relation $p |- ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( A LIndF W <-> A. h e. (
    Base ` ( ( Scalar ` W ) freeLMod I ) ) ( ( GodLinearEval ( W , I , A ) ` h
    ) = ( 0g ` W ) -> h = ( 0g ` ( ( Scalar ` W ) freeLMod I ) ) ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq
    wi vh cW csca cfv cI cfrlm co cbs cfv wral cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vz cA cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW csca
    cfv cW cW cvsca cfv cA cI cW cgd-lineval cW csca cfv cI cfrlm co cI cvv cW
    csca cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv
    eqid cW cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv eqidd cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl islindf5 cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv
    cI cfrlm co cW cghm co wcel cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1 vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv
    wral wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW cghm co wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmghm syl vh cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cW csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co c0g cfv cW c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs
    cfv eqid cW csca cfv cI cfrlm co c0g cfv eqid cW c0g cfv eqid ghmf1 syl
    bitrd
  $.
$}
${
  $( GOD1TEXT:220406:220954 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-constant-zero-coefficient-tuple-is-the-trivial-linear-relation $p |- ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ( I X. { ( 0g ` (
    Scalar ` W ) ) } ) e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) /\ (
    GodLinearEval ( W , I , A ) ` ( I X. { ( 0g ` ( Scalar ` W ) ) } ) ) = (
    0g ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW csca cfv c0g cfv
    csn cxp cW csca cfv cI cfrlm co cbs cfv wcel cI cW csca cfv c0g cfv csn
    cxp cA cI cW cgd-lineval cfv cW c0g cfv wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cI cW csca cfv c0g cfv csn cxp cW csca cfv cI cfrlm
    co c0g cfv cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv crg wcel cI cvv wcel cI cW csca cfv c0g cfv
    csn cxp cW csca cfv cI cfrlm co c0g cfv wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cW csca cfv crg wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW csca cfv cW
    cW csca cfv eqid lmodring syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp2 syl cW csca cfv cW csca cfv cI cfrlm co cI
    cvv cW csca cfv c0g cfv cW csca cfv cI cfrlm co eqid cW csca cfv c0g cfv
    eqid frlm0 syl2anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cI cfrlm co cgrp wcel cW csca cfv cI cfrlm co c0g cfv cW csca cfv
    cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cI cfrlm co clmod wcel cW csca cfv cI cfrlm co cgrp wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel
    cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI
    cfrlm co cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co
    lmodgrp syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cW
    csca cfv cI cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca
    cfv cI cfrlm co c0g cfv eqid grpidcl syl eqeltrd cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cW csca cfv c0g cfv csn cxp cA cI cW
    cgd-lineval cfv cW csca cfv cI cfrlm co c0g cfv cA cI cW cgd-lineval cfv
    cW c0g cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW csca
    cfv c0g cfv csn cxp cW csca cfv cI cfrlm co c0g cfv cA cI cW cgd-lineval
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv crg wcel cI
    cvv wcel cI cW csca cfv c0g cfv csn cxp cW csca cfv cI cfrlm co c0g cfv
    wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl cW csca cfv cW cW csca cfv eqid lmodring syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW csca
    cfv cW csca cfv cI cfrlm co cI cvv cW csca cfv c0g cfv cW csca cfv cI
    cfrlm co eqid cW csca cfv c0g cfv eqid frlm0 syl2anc fveq2d cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co cW cghm co wcel cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI
    cW cgd-lineval cW csca cfv cI cfrlm co cW cghm co wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmghm syl cW csca cfv cI cfrlm co cW cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co c0g cfv cW c0g cfv cW csca cfv cI
    cfrlm co c0g cfv eqid cW c0g cfv eqid ghmid syl eqtrd jca
  $.
$}
${
  $( GOD1TEXT:220954:221364 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-dependent-family-admits-a-nonzero-coefficient-relation $p |- ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( -. A LIndF W <-> E. h e.
    ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ( ( GodLinearEval ( W , I , A ) `
    h ) = ( 0g ` W ) /\ -. h = ( 0g ` ( ( Scalar ` W ) freeLMod I ) ) ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wn vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co
    c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs cfv wrex vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq
    wn wa vh cW csca cfv cI cfrlm co cbs cfv wrex cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr wn vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca
    cfv cI cfrlm co cbs cfv wrex wn wn vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv
    cI cfrlm co cbs cfv wrex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr wn vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv
    wral wn vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv
    cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs cfv wrex wn
    wn cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co
    c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv wral cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 vh cv cA cI cW cgd-lineval cfv
    cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca
    cfv cI cfrlm co cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a vz cA cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW
    cvsca cfv cA cI cW cgd-lineval cW csca cfv cI cfrlm co cI cvv cW csca cfv
    cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW
    cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv eqidd cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW
    cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl islindf5 cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv
    cI cfrlm co cW cghm co wcel cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1 vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv
    wral wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW cghm co wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmghm syl vh cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cW csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co c0g cfv cW c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs
    cfv eqid cW csca cfv cI cfrlm co c0g cfv eqid cW c0g cfv eqid ghmf1 syl
    bitrd notbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv
    wceq wi vh cW csca cfv cI cfrlm co cbs cfv wral vh cv cA cI cW cgd-lineval
    cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW
    csca cfv cI cfrlm co cbs cfv wrex wn vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI
    cfrlm co cbs cfv wral vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs
    cfv wrex wn wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA
    cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g
    cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv dfral2 a1i notbid bitrd vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co
    c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs cfv wrex wn wn vh cv cA
    cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g
    cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs cfv wrex wb cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv cW c0g cfv
    wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv cI
    cfrlm co cbs cfv wrex vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs
    cfv wrex wn wn vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW
    csca cfv cI cfrlm co c0g cfv wceq wi wn vh cW csca cfv cI cfrlm co cbs cfv
    wrex notnotb bicomi a1i bitrd cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI
    cfrlm co c0g cfv wceq wi wn vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq
    vh cv cW csca cfv cI cfrlm co c0g cfv wceq wn wa vh cW csca cfv cI cfrlm
    co cbs cfv vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca
    cfv cI cfrlm co c0g cfv wceq wi wn vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wn wa wb cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq pm4.61 a1i rexbidv
    bitrd
  $.
$}
${
  $( GOD1TEXT:220954:221364 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-finite-family-independence-tests-every-coefficient-tuple $p |- ( ( W e.
    LMod /\ I e. Fin /\ A : I --> ( Base ` W ) ) -> ( A LIndF W <-> A. h e. (
    ( Base ` ( Scalar ` W ) ) ^m I ) ( ( GodLinearEval ( W , I , A ) ` h ) = (
    0g ` W ) -> h = ( 0g ` ( ( Scalar ` W ) freeLMod I ) ) ) ) ) $=
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr vh cv
    cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g
    cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv wral vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq
    wi vh cW csca cfv cbs cfv cI cmap co wral cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca
    cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv wral wb
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod
    wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf simp1 syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cfn wcel cI cvv wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW clmod
    wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf simp2 syl cI cfn elex syl cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cW
    cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl 3jca cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 vh cv cA cI cW cgd-lineval cfv
    cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca
    cfv cI cfrlm co cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a vz cA cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW csca cfv cW cW
    cvsca cfv cA cI cW cgd-lineval cW csca cfv cI cfrlm co cI cvv cW csca cfv
    cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid cW
    cvsca cfv eqid vz cA cI cW df-gd-lineval cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv eqidd cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW
    cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl islindf5 cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv
    cI cfrlm co cW cghm co wcel cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1 vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv
    cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv
    wral wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW cghm co wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmghm syl vh cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cW csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co c0g cfv cW c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs
    cfv eqid cW csca cfv cI cfrlm co c0g cfv eqid cW c0g cfv eqid ghmf1 syl
    bitrd syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq
    wi vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI
    cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv cW csca cfv
    cbs cfv cI cmap co cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs cfv cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW csca cfv cbs cfv cI
    cmap co cW csca cfv cI cfrlm co cbs cfv wceq cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI
    cfn wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cfn wcel cI cW cbs cfv cA wf simp2 syl cI cW
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqcomd
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq
    wi biidd raleqbidv bitrd
  $.
$}
${
  $( GOD1PRF:219930:220406 $)
  $d h j z f g x $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h N $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j N $.
  $d j X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z N $.
  $d z X $.
  $d f W $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d f N $.
  $d f X $.
  $d g W $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d g N $.
  $d g X $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d x U $.
  $d x N $.
  $d x X $.
  gd-evaluation-of-coefficient-difference-is-vector-difference $p |- ( ( ( W
    e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base ` ( ( Scalar
    ` W ) freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) ->
    ( ( U ( -g ` ( ( Scalar ` W ) freeLMod I ) ) N ) e. ( Base ` ( ( Scalar `
    W ) freeLMod I ) ) /\ ( GodLinearEval ( W , I , A ) ` ( U ( -g ` ( (
    Scalar ` W ) freeLMod I ) ) N ) ) = ( ( GodLinearEval ( W , I , A ) ` U )
    ( -g ` W ) ( GodLinearEval ( W , I , A ) ` N ) ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca
    cfv cI cfrlm co csg cfv co cW csca cfv cI cfrlm co cbs cfv wcel cU cN cW
    csca cfv cI cfrlm co csg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW csg cfv co wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW csca cfv cI cfrlm
    co cgrp wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel cU cN cW csca cfv cI cfrlm co csg cfv co cW csca cfv
    cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cI cfrlm co clmod wcel cW csca cfv cI cfrlm co cgrp wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel
    cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI
    cfrlm co cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co
    lmodgrp syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cW
    csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel simp3 syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cW
    csca cfv cI cfrlm co csg cfv cU cN cW csca cfv cI cfrlm co cbs cfv eqid cW
    csca cfv cI cfrlm co csg cfv eqid grpsubcl syl3anc cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cA cI cW cgd-lineval cW csca cfv cI
    cfrlm co cW cghm co wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel cU cN cW csca cfv cI cfrlm co csg cfv co
    cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv cW csg cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cI cW cgd-lineval cW csca cfv cI cfrlm co cW cghm co wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv
    cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval cW csca cfv cI cfrlm co
    cW cghm co wcel cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism
    cW csca cfv cI cfrlm co cW cA cI cW cgd-lineval lmghm syl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cN cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp3 syl cW csca cfv
    cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cW cU cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co csg cfv cW csg cfv cN cW csca cfv cI cfrlm co cbs cfv
    eqid cW csca cfv cI cfrlm co csg cfv eqid cW csg cfv eqid ghmsub syl3anc
    jca
  $.
$}
${
  $( GOD1PRF:219930:220406 $)
  gd-coefficient-difference-is-pointwise-ring-difference $p |- ( ( ( W e. LMod
    /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) -> ( U (
    -g ` ( ( Scalar ` W ) freeLMod I ) ) N ) = ( U oF ( -g ` ( Scalar ` W ) )
    N ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cU cN cI cW csca cfv cI cfrlm co csg cfv cW
    csca cfv csg cfv cvv cW csca cfv cI cfrlm co cW csca cfv cI cfrlm co eqid
    cW csca cfv cI cfrlm co cbs cfv eqid cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cW csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl cW csca cfv cW cW csca cfv
    eqid lmodring syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp3
    syl cW csca cfv csg cfv eqid cW csca cfv cI cfrlm co csg cfv eqid
    frlmsubgval
  $.
$}

${
  $( GOD1PRF:222249:222674 $)
  gd-adding-coefficients-preserves-evaluation-exactly-for-a-linear-relation $p
    |- ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base `
    ( ( Scalar ` W ) freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W ) freeLMod
    I ) ) ) -> ( ( GodLinearEval ( W , I , A ) ` N ) = ( 0g ` W ) <-> (
    GodLinearEval ( W , I , A ) ` ( U ( +g ` ( ( Scalar ` W ) freeLMod I ) ) N
    ) ) = ( GodLinearEval ( W , I , A ) ` U ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW
    cgd-lineval cfv cW c0g cfv wceq cU cN cW csca cfv cI cfrlm co cplusg cfv
    co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval
    cfv cW c0g cfv wceq cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW
    cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval cfv cW c0g cfv
    wceq wa cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cU cA cI cW cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW cplusg cfv
    co cU cA cI cW cgd-lineval cfv cW c0g cfv cW cplusg cfv co cU cA cI cW
    cgd-lineval cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cN cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg
    cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv cW cplusg cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval cfv cW c0g cfv wceq
    simpl cA cU cI cN cW gd-linear-evaluation-adds-the-coefficient-tuples syl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cN cA cI cW cgd-lineval cfv cW c0g cfv
    cU cA cI cW cgd-lineval cfv cW cplusg cfv cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval cfv cW c0g cfv wceq
    simpr oveq2d cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cN cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cU cA cI cW cgd-lineval cfv cW c0g cfv cW
    cplusg cfv co cU cA cI cW cgd-lineval cfv wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval cfv cW c0g cfv
    wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW cbs cfv cW cplusg cfv cW cU cA cI cW cgd-lineval cfv cW c0g cfv cW cbs
    cfv eqid cW cplusg cfv eqid cW c0g cfv eqid cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cW cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp1 syl cW lmodgrp syl syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cU cA cI cW cgd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca
    cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl ffvelcdmd
    grpridd syl 3eqtrd ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cU cA cI cW cgd-lineval cfv wceq cN cA cI cW cgd-lineval cfv cW c0g
    cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN
    cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv wceq wa cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv cW cplusg cfv co cU cA cI cW cgd-lineval cfv cW c0g cfv cW
    cplusg cfv co wceq cN cA cI cW cgd-lineval cfv cW c0g cfv wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI
    cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq wa cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW
    cgd-lineval cfv cU cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cN
    cA cI cW cgd-lineval cfv cW cplusg cfv co cU cA cI cW cgd-lineval cfv cW
    c0g cfv cW cplusg cfv co cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cU cA cI cW cgd-lineval cfv wceq simpr cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co
    cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq wa cU cN cW csca
    cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW cplusg cfv co cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI
    cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA
    cI cW cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW cplusg cfv co wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv
    cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq simpl cA cU cI cN cW
    gd-linear-evaluation-adds-the-coefficient-tuples syl eqcomd cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI
    cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cU cA cI cW cgd-lineval cfv cW c0g cfv cW cplusg cfv co cU cA cI cW
    cgd-lineval cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cU cA cI cW cgd-lineval cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cW cbs cfv cW cplusg cfv cW cU cA cI cW
    cgd-lineval cfv cW c0g cfv cW cbs cfv eqid cW cplusg cfv eqid cW c0g cfv
    eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW cgrp wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW cgrp wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl
    cW lmodgrp syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cU cA cI cW cgd-lineval cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl ffvelcdmd
    grpridd syl 3eqtr4d cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval
    cfv cU cA cI cW cgd-lineval cfv wceq wa cW cgrp wcel cN cA cI cW
    cgd-lineval cfv cW cbs cfv wcel cW c0g cfv cW cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cW cbs cfv wcel w3a cU cA cI cW cgd-lineval cfv cN cA cI
    cW cgd-lineval cfv cW cplusg cfv co cU cA cI cW cgd-lineval cfv cW c0g cfv
    cW cplusg cfv co wceq cN cA cI cW cgd-lineval cfv cW c0g cfv wceq wb cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv
    cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA
    cI cW cgd-lineval cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm
    co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cW cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl cW lmodgrp syl syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co
    cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq wa cN cA cI cW
    cgd-lineval cfv cW cbs cfv wcel cW c0g cfv cW cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cW cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW
    cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cN cA cI cW cgd-lineval cfv cW cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN
    cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cN cA cI cW
    cgd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cN cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp3 syl ffvelcdmd
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW
    csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW c0g cfv cW cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI
    cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA
    cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW cgrp wcel cW c0g cfv
    cW cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW cgrp wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf simp1 syl cW lmodgrp syl syl cW cbs cfv cW cW c0g cfv cW cbs cfv eqid
    cW c0g cfv eqid grpidcl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co cplusg cfv co cA cI cW
    cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cA cI cW cgd-lineval cfv cW cbs
    cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN
    cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cU cA cI cW
    cgd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl ffvelcdmd
    syl 3jca cW cbs cfv cW cplusg cfv cW cN cA cI cW cgd-lineval cfv cW c0g
    cfv cU cA cI cW cgd-lineval cfv cW cbs cfv eqid cW cplusg cfv eqid grplcan
    syl2anc mpbid ex impbid
  $.
$}
${
  $( GOD1PRF:219930:220406 $)
  gd-equal-evaluations-are-exactly-those-with-a-coefficient-relation-as-difference
    $p |- ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. (
    Base ` ( ( Scalar ` W ) freeLMod I ) ) /\ N e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) ) -> ( ( GodLinearEval ( W , I , A ) ` U ) = (
    GodLinearEval ( W , I , A ) ` N ) <-> ( GodLinearEval ( W , I , A ) ` ( U
    ( -g ` ( ( Scalar ` W ) freeLMod I ) ) N ) ) = ( 0g ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca
    cfv cI cfrlm co csg cfv co cA cI cW cgd-lineval cfv cW c0g cfv wceq cU cA
    cI cW cgd-lineval cfv cN cA cI cW cgd-lineval cfv wceq cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co
    csg cfv co cA cI cW cgd-lineval cfv cW c0g cfv wceq cU cA cI cW
    cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW csg cfv co cW c0g cfv wceq
    cU cA cI cW cgd-lineval cfv cN cA cI cW cgd-lineval cfv wceq cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI
    cfrlm co csg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv
    cN cA cI cW cgd-lineval cfv cW csg cfv co cW c0g cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cN cW csca cfv cI cfrlm co csg
    cfv co cW csca cfv cI cfrlm co cbs cfv wcel cU cN cW csca cfv cI cfrlm co
    csg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cN cA cI
    cW cgd-lineval cfv cW csg cfv co wceq wa cU cN cW csca cfv cI cfrlm co csg
    cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv cW csg cfv co wceq cA cU cI cN cW
    gd-evaluation-of-coefficient-difference-is-vector-difference cU cN cW csca
    cfv cI cfrlm co csg cfv co cW csca cfv cI cfrlm co cbs cfv wcel cU cN cW
    csca cfv cI cfrlm co csg cfv co cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv cN cA cI cW cgd-lineval cfv cW csg cfv co wceq simpr syl
    eqeq1d cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW cgrp
    wcel cU cA cI cW cgd-lineval cfv cW cbs cfv wcel cN cA cI cW cgd-lineval
    cfv cW cbs cfv wcel cU cA cI cW cgd-lineval cfv cN cA cI cW cgd-lineval
    cfv cW csg cfv co cW c0g cfv wceq cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv wceq wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW cgrp wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv
    wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp1
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf simp1 syl cW lmodgrp syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cU cA cI cW
    cgd-lineval cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs
    cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cN cW csca cfv cI cfrlm co cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp2 syl ffvelcdmd
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cN cA cI cW cgd-lineval cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv
    cI cfrlm co cbs cfv wcel w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co
    cbs cfv wcel simp1 syl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cN cW
    csca cfv cI cfrlm co cbs cfv wcel w3a cN cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cN cW csca cfv cI cfrlm co cbs cfv wcel simp3 syl ffvelcdmd
    cW cbs cfv cW cW csg cfv cU cA cI cW cgd-lineval cfv cN cA cI cW
    cgd-lineval cfv cW c0g cfv cW cbs cfv eqid cW c0g cfv eqid cW csg cfv eqid
    grpsubeq0 syl3anc bitrd bicomd
  $.
$}

${
  $( GOD1PRF:222249:222674 $)
  $d h z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-attainable-vector-has-unique-coefficients-iff-family-is-independent $p |-
    ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ U e. ( Base ` (
    ( Scalar ` W ) freeLMod I ) ) /\ ( GodLinearEval ( W , I , A ) ` U ) = X )
    -> ( E! z e. ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ( GodLinearEval ( W
    , I , A ) ` z ) = X <-> A LIndF W ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu cA cW
    clindf wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    cA cW clindf wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa cA cW clindf wbr vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh
    cv cW csca cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs
    cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca cfv cI cfrlm
    co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW
    csca cfv cI cfrlm co c0g cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cU vh cv cW csca cfv cI
    cfrlm co cplusg cfv co cU cW csca cfv cI cfrlm co c0g cfv cW csca cfv cI
    cfrlm co cplusg cfv co wceq vh cv cW csca cfv cI cfrlm co c0g cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa cU vh cv cW csca cfv cI cfrlm co cplusg cfv co cU cU cW
    csca cfv cI cfrlm co c0g cfv cW csca cfv cI cfrlm co cplusg cfv co cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa vz cv cA cI cW cgd-lineval cfv cX wceq cU vh cv cW csca
    cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cX wceq cU cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv cU vh cv cW
    csca cfv cI cfrlm co cplusg cfv co cU vz cv cU vh cv cW csca cfv cI cfrlm
    co cplusg cfv co wceq vz cv cA cI cW cgd-lineval cfv cU vh cv cW csca cfv
    cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cX vz cv cU vh cv cW
    csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval fveq2 eqeq1d vz cv
    cU wceq vz cv cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cX vz
    cv cU cA cI cW cgd-lineval fveq2 eqeq1d cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX
    wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv
    cI cfrlm co cbs cfv wreu cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu simpr syl syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW csca cfv
    cI cfrlm co clmod wcel cU cW csca cfv cI cfrlm co cbs cfv wcel vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel cU vh cv cW csca cfv cI cfrlm co cplusg
    cfv co cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq simp1 syl syl syl syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW
    clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmlmod1 syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX
    wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval
    cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv
    cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq simp2 syl syl syl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpr syl cW csca cfv cI cfrlm co cplusg cfv cW csca cfv cI cfrlm co
    cbs cfv cW csca cfv cI cfrlm co cU vh cv cW csca cfv cI cfrlm co cbs cfv
    eqid cW csca cfv cI cfrlm co cplusg cfv eqid lmodvacl syl3anc cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp2 syl syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval
    cfv cW c0g cfv wceq wa cU vh cv cW csca cfv cI cfrlm co cplusg cfv co cA
    cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv cX cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa vh cv cA
    cI cW cgd-lineval cfv cW c0g cfv wceq cU vh cv cW csca cfv cI cfrlm co
    cplusg cfv co cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel w3a vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq
    cU vh cv cW csca cfv cI cfrlm co cplusg cfv co cA cI cW cgd-lineval cfv cU
    cA cI cW cgd-lineval cfv wceq wb cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX
    wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp1 syl syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval
    cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp2 syl syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval
    cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel simpr syl 3jca cA cU cI vh cv cW
    gd-adding-coefficients-preserves-evaluation-exactly-for-a-linear-relation
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval
    cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cU cA cI cW
    cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cU cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cA cI cW
    cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cA cI cW
    cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp3 syl
    syl syl syl eqtrd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cU
    cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa cU cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cA cI cW
    cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cA cI cW
    cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp3 syl
    syl syl syl reu2eqd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW csca
    cfv cI cfrlm co cplusg cfv cW csca cfv cI cfrlm co cU cW csca cfv cI cfrlm
    co c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co
    cplusg cfv eqid cW csca cfv cI cfrlm co c0g cfv eqid cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cgrp wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq simp1 syl syl syl syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co clmod wcel cW csca cfv cI
    cfrlm co cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI
    cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI
    cfrlm co clmod wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co lmodgrp syl
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv
    cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp2 syl syl
    syl syl grpridd eqtr4d cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq wa cW csca cfv cI cfrlm co cgrp wcel vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel cW csca cfv cI cfrlm co c0g cfv cW
    csca cfv cI cfrlm co cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel
    w3a cU vh cv cW csca cfv cI cfrlm co cplusg cfv co cU cW csca cfv cI cfrlm
    co c0g cfv cW csca cfv cI cfrlm co cplusg cfv co wceq vh cv cW csca cfv cI
    cfrlm co c0g cfv wceq wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI
    cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cgrp wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq simp1 syl syl syl syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co clmod wcel cW csca cfv cI
    cfrlm co cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI
    cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI
    cfrlm co clmod wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co lmodgrp syl
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv
    cW c0g cfv wceq wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel cW csca cfv
    cI cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv wcel cU cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval
    cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv
    cI cfrlm co cbs cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co c0g cfv cW csca cfv cI
    cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs
    cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca
    cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv
    cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq simp1 syl syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cgrp wcel cW csca cfv cI cfrlm co c0g cfv cW csca cfv cI cfrlm co
    cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cI cfrlm co clmod wcel cW csca cfv cI cfrlm co cgrp wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm
    co cW clmhm co wcel cW csca cfv cI cfrlm co clmod wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co lmodgrp syl
    cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cW csca cfv cI
    cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm
    co c0g cfv eqid grpidcl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv
    cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA
    cI cW cgd-lineval cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq simpl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa cU cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa vh
    cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq simp2 syl syl syl syl 3jca cW
    csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cplusg cfv cW csca
    cfv cI cfrlm co vh cv cW csca cfv cI cfrlm co c0g cfv cU cW csca cfv cI
    cfrlm co cbs cfv eqid cW csca cfv cI cfrlm co cplusg cfv eqid grplcan
    syl2anc mpbid ex ralrimiva cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cv cW csca
    cfv cI cfrlm co c0g cfv wceq wi vh cW csca cfv cI cfrlm co cbs cfv wral wb
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW
    csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    simp1 syl syl cA vh cI cW
    gd-independent-family-has-only-the-zero-coefficient-relation syl mpbird ex
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr
    vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv
    wreu cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf
    wbr wa vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca cfv cI cfrlm co
    cbs cfv wreu vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a cA cW clindf wbr wa vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca
    cfv cI cfrlm co cbs cfv cU cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cU cA cI cW cgd-lineval
    cfv wceq vh cv cA cI cW cgd-lineval cfv cX wceq vh cv cU wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs
    cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa cU cA cI cW cgd-lineval cfv cX vh
    cv cA cI cW cgd-lineval cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr
    wa cU cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cU cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cA cW clindf wbr simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a cU cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq simp3 syl syl syl eqeq2d cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI
    cW cgd-lineval wf1 vh cv cW csca cfv cI cfrlm co cbs cfv wcel cU cW csca
    cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cU cA cI cW
    cgd-lineval cfv wceq vh cv cU wceq wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa cA cW clindf wbr cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1 cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr
    wa cA cW clindf wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm
    co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr
    simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW
    clindf wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 wb cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI
    cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf
    wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv
    wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU
    cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq
    w3a cA cW clindf wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv
    cX wceq simp1 syl syl syl cA cI cW
    gd-independent-family-has-injective-coefficient-evaluation syl mpbid cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co
    cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW csca cfv cI cfrlm
    co cbs cfv wcel cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel simpr cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv
    cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX wceq w3a cA cW
    clindf wbr wa cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval cfv cX
    wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI
    cW cgd-lineval cfv cX wceq w3a cA cW clindf wbr simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA
    cI cW cgd-lineval cfv cX wceq w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW cgd-lineval
    cfv cX wceq w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel
    cU cA cI cW cgd-lineval cfv cX wceq w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cU cW csca cfv cI cfrlm co cbs cfv wcel cU cA cI cW
    cgd-lineval cfv cX wceq simp2 syl syl syl jca cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv vh cv cU cA cI cW cgd-lineval f1fveq syl2anc bitr3d reu6dv
    vh cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI cW cgd-lineval cfv cX
    wceq vh vz cW csca cfv cI cfrlm co cbs cfv vh cv vz cv wceq vh cv cA cI cW
    cgd-lineval cfv vz cv cA cI cW cgd-lineval cfv cX vh cv vz cv cA cI cW
    cgd-lineval fveq2 eqeq1d cbvreuv sylib ex impbid
  $.
$}

${
  $( GOD1TEXT:221848:222249 $)
  $d h z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-uniqueness-at-any-vector-in-evaluation-range-characterizes-independence
    $p |- ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ X e. ran
    GodLinearEval ( W , I , A ) ) -> ( E! z e. ( Base ` ( ( Scalar ` W )
    freeLMod I ) ) ( GodLinearEval ( W , I , A ) ` z ) = X <-> A LIndF W ) )
    $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval
    crn wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca cfv cI cfrlm
    co cbs cfv wrex vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu cA cW clindf wbr wb cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa cX cA cI cW
    cgd-lineval crn wcel vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cX cA cI cW cgd-lineval crn wcel simpr cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cbs cfv wfn cX cA cI cW cgd-lineval crn wcel vh cv cA
    cI cW cgd-lineval cfv cX wceq vh cW csca cfv cI cfrlm co cbs cfv wrex wb
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval
    crn wcel wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs cfv wfn cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel simpl cA cI
    cW gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval ffn syl vh cW
    csca cfv cI cfrlm co cbs cfv cX cA cI cW cgd-lineval fvelrnb syl mpbid cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI cW cgd-lineval
    cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb vh
    cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu cA cW
    clindf wbr wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI
    cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    vh cv cA cI cW cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cW csca cfv cI cfrlm co cbs cfv wcel vh cv cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX
    wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel vh cv cA cI cW cgd-lineval cfv cX wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel
    wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cX wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI
    cW cgd-lineval crn wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW
    cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval
    crn wcel simpl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW
    cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cX wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq simpr 3jca vz cA vh
    cv cI cW cX
    gd-attainable-vector-has-unique-coefficients-iff-family-is-independent syl
    ex rexlimdva mpd
  $.
$}
${
  $( GOD1TEXT:221848:222249 $)
  $d h z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-finite-combination-has-unique-coefficient-tuple-iff-family-is-independent
    $p |- ( ( ( W e. LMod /\ I e. Fin /\ A : I --> ( Base ` W ) ) /\ X e. ( (
    LSpan ` W ) ` ran A ) ) -> ( E! z e. ( ( Base ` ( Scalar ` W ) ) ^m I ) (
    W gsum ( z oF ( .s ` W ) A ) ) = X <-> A LIndF W ) ) $=
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv
    cfv wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu cW vz cv cA cW cvsca cfv cof co cgsu co cX wceq vz cW csca
    cfv cbs cfv cI cmap co wreu cA cW clindf wbr cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vz cv cA
    cI cW cgd-lineval cfv cX wceq vz cW csca cfv cbs cfv cI cmap co wreu cW vz
    cv cA cW cvsca cfv cof co cgsu co cX wceq vz cW csca cfv cbs cfv cI cmap
    co wreu cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW
    clspn cfv cfv wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI
    cW cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv cW csca cfv
    cbs cfv cI cmap co cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA
    crn cW clspn cfv cfv wcel wa cW csca cfv cbs cfv cI cmap co cW csca cfv cI
    cfrlm co cbs cfv cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA
    crn cW clspn cfv cfv wcel wa cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs cfv wceq cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv
    wcel simpl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel
    cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs cfv wceq cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cI cfn wcel cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp2 syl
    cI cW gd-finite-coefficient-module-carrier-is-the-full-finite-power syl
    syl eqcomd cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW
    clspn cfv cfv wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq biidd
    reueqbidv cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW
    clspn cfv cfv wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq cW vz cv cA
    cW cvsca cfv cof co cgsu co cX wceq vz cW csca cfv cbs cfv cI cmap co cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv
    wcel wa vz cv cW csca cfv cbs cfv cI cmap co wcel wa vz cv cA cI cW
    cgd-lineval cfv cW vz cv cA cW cvsca cfv cof co cgsu co cX cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa vz
    cv cW csca cfv cbs cfv cI cmap co wcel wa vz cv cW csca cfv cI cfrlm co
    cbs cfv wcel vz cv cA cI cW cgd-lineval cfv cW vz cv cA cW cvsca cfv cof
    co cgsu co wceq cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA
    crn cW clspn cfv cfv wcel wa vz cv cW csca cfv cbs cfv cI cmap co wcel wa
    vz cv cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs cfv cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv
    wcel wa vz cv cW csca cfv cbs cfv cI cmap co wcel simpr cW clmod wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa vz cv
    cW csca cfv cbs cfv cI cmap co wcel wa cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa cW csca cfv cbs cfv cI
    cmap co cW csca cfv cI cfrlm co cbs cfv wceq cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa vz cv cW csca cfv
    cbs cfv cI cmap co wcel simpl cW clmod wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a cX cA crn cW clspn cfv cfv wcel wa cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co
    cbs cfv wceq cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn
    cW clspn cfv cfv wcel simpl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cfn wcel cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs
    cfv wceq cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    simp2 syl cI cW
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl syl syl
    eleqtrd cA vz cv cI cW
    gd-linear-evaluation-value-is-sum-of-scalar-multiples syl eqeq1d reubidva
    bitrd cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn
    cfv cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI
    cW cgd-lineval crn wcel wa vz cv cA cI cW cgd-lineval cfv cX wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv
    cfv wcel wa cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel simpl cW clmod wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    simp1 syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cI
    cvv wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    simp2 syl cI cfn elex syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf simp3 syl 3jca syl cW clmod wcel cI cfn wcel cI
    cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa cX cA crn cW clspn
    cfv cfv cA cI cW cgd-lineval crn cW clmod wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cX cA crn cW clspn cfv cfv wcel simpr cW clmod wcel cI cfn wcel
    cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval crn cA crn cW
    clspn cfv cfv wceq cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cX cA
    crn cW clspn cfv cfv wcel wa cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cX cA crn cW clspn cfv cfv wcel simpl cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf simp1 syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI
    cfn wcel cI cvv wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf simp2 syl cI cfn elex syl cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cW cbs
    cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl 3jca syl cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family syl eleqtrrd jca cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca cfv cI cfrlm co
    cbs cfv wrex vz cv cA cI cW cgd-lineval cfv cX wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu cA cW clindf wbr wb cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa cX cA cI cW
    cgd-lineval crn wcel vh cv cA cI cW cgd-lineval cfv cX wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cX cA cI cW cgd-lineval crn wcel simpr cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cbs cfv wfn cX cA cI cW cgd-lineval crn wcel vh cv cA
    cI cW cgd-lineval cfv cX wceq vh cW csca cfv cI cfrlm co cbs cfv wrex wb
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval
    crn wcel wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs cfv wfn cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel simpl cA cI
    cW gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval ffn syl vh cW
    csca cfv cI cfrlm co cbs cfv cX cA cI cW cgd-lineval fvelrnb syl mpbid cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI cW cgd-lineval
    cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb vh
    cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq vz cv cA cI cW
    cgd-lineval cfv cX wceq vz cW csca cfv cI cfrlm co cbs cfv wreu cA cW
    clindf wbr wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI
    cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    vh cv cA cI cW cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cW csca cfv cI cfrlm co cbs cfv wcel vh cv cA cI
    cW cgd-lineval cfv cX wceq w3a vz cv cA cI cW cgd-lineval cfv cX wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX
    wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel vh cv cA cI cW cgd-lineval cfv cX wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn
    wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel
    wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv cX wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI
    cW cgd-lineval crn wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW
    cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval
    crn wcel simpl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cX cA cI cW
    cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv cX wceq simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cX cA cI cW cgd-lineval crn wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv cX wceq simpr 3jca vz cA vh
    cv cI cW cX
    gd-attainable-vector-has-unique-coefficients-iff-family-is-independent syl
    ex rexlimdva mpd syl bitr3d
  $.
$}

${
  $( GOD1TEXT:221364:221848 $)
  gd-independent-family-over-nonzero-ring-has-distinct-vectors $p |- ( ( ( W
    e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( Scalar ` W ) e. NzRing
    /\ A LIndF W ) -> A : I -1-1-> ( Base ` W ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA
    cW clindf wbr w3a cA cdm cW cbs cfv cA wf1 cI cW cbs cfv cA wf1 cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW
    clindf wbr w3a cW clmod wcel cW csca cfv cnzr wcel cA cW clindf wbr cA cdm
    cW cbs cfv cA wf1 cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cA cW clindf wbr w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW
    clindf wbr simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cnzr wcel cA cW clindf wbr w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cW csca cfv
    cnzr wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cnzr wcel cA cW clindf wbr w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr simp2 syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr
    wcel cA cW clindf wbr w3a cA cW clindf wbr cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW
    clindf wbr simp3 syl cW cbs cfv cA cW csca cfv cW cW cbs cfv eqid cW csca
    cfv eqid lindff1 syl3anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cnzr wcel cA cW clindf wbr w3a cA cdm cI cW cbs cfv cW cbs cfv
    cA cA cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr
    wcel cA cW clindf wbr w3a cA eqidd cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cI cW cbs cfv cA wf
    cA cdm cI wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cA cW clindf wbr w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW clindf wbr w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW
    clindf wbr simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp3 syl syl cI cW cbs cfv cA fdm syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cA cW
    clindf wbr w3a cW cbs cfv eqidd f1eq123d mpbid
  $.
$}
${
  $( GOD1TEXT:221364:221848 $)
  $d x k $.
  $d x W $.
  $d x I $.
  $d x A $.
  $d k W $.
  $d k I $.
  $d k A $.
  gd-every-vector-family-over-singleton-scalar-ring-is-independent $p |- ( ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( Base ` ( Scalar ` W
    ) ) = { ( 0g ` ( Scalar ` W ) ) } ) -> A LIndF W ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW
    csca cfv c0g cfv csn wceq wa cA cW clindf wbr vk cv vx cv cA cfv cW cvsca
    cfv co cA cI vx cv csn cdif cima cW clspn cfv cfv wcel wn vk cW csca cfv
    cbs cfv cW csca cfv c0g cfv csn cdif wral vx cI wral cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn
    wceq wa vk cv vx cv cA cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW
    clspn cfv cfv wcel wn vk cW csca cfv cbs cfv cW csca cfv c0g cfv csn cdif
    wral vx cI cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cbs cfv cW csca cfv c0g cfv csn wceq wa vx cv cI wcel wa vk cv vx cv cA
    cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW clspn cfv cfv wcel wn vk
    cW csca cfv cbs cfv cW csca cfv c0g cfv csn cdif wral vk cv vx cv cA cfv
    cW cvsca cfv co cA cI vx cv csn cdif cima cW clspn cfv cfv wcel wn vk c0
    wral vk cv vx cv cA cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW clspn
    cfv cfv wcel wn vk c0 wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq wa vx cv cI wcel wa
    vk cv vx cv cA cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW clspn cfv
    cfv wcel wn vk ral0 a1i cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq wa vx cv cI wcel wa vk cv
    vx cv cA cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW clspn cfv cfv
    wcel wn vk cW csca cfv cbs cfv cW csca cfv c0g cfv csn cdif c0 cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv
    c0g cfv csn wceq wa vx cv cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq wa cW csca
    cfv cbs cfv cW csca cfv c0g cfv csn cdif c0 wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq
    wa vx cv cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq wa cW csca cfv cbs cfv cW
    csca cfv c0g cfv csn cdif cW csca cfv c0g cfv csn cW csca cfv c0g cfv csn
    cdif c0 cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs
    cfv cW csca cfv c0g cfv csn wceq wa cW csca cfv cbs cfv cW csca cfv c0g
    cfv csn cW csca cfv c0g cfv csn cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn wceq simpr difeq1d cW
    csca cfv c0g cfv csn difid eqtrdi syl raleqdv mpbird ralrimiva cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv
    c0g cfv csn wceq wa cW cvv wcel cI cvv wcel cI cW cbs cfv cA wf cA cW
    clindf wbr vk cv vx cv cA cfv cW cvsca cfv co cA cI vx cv csn cdif cima cW
    clspn cfv cfv wcel wn vk cW csca cfv cbs cfv cW csca cfv c0g cfv csn cdif
    wral vx cI wral wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cbs cfv cW csca cfv c0g cfv csn wceq wa cW clmod wcel cW cvv wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW
    csca cfv c0g cfv csn wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cbs cfv cW csca cfv c0g cfv csn wceq simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl syl cW clmod elex syl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW
    csca cfv c0g cfv csn wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cbs cfv cW csca cfv c0g cfv csn wceq simpl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl syl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv cW csca cfv c0g cfv csn
    wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA
    wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cbs cfv
    cW csca cfv c0g cfv csn wceq simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv
    cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf simp3 syl syl vx cW cbs cfv cW csca cfv cW
    cvsca cfv vk cA cI cW clspn cfv cW csca cfv cbs cfv cW cvv cvv cW csca cfv
    c0g cfv cW cbs cfv eqid cW cvsca cfv eqid cW clspn cfv eqid cW csca cfv
    eqid cW csca cfv cbs cfv eqid cW csca cfv c0g cfv eqid islindf2 syl3anc
    mpbird
  $.
$}
${
  $( GOD1TEXT:221364:221848 $)
  gd-vector-family-containing-zero-is-dependent-over-nonzero-ring $p |- ( ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( Scalar ` W ) e.
    NzRing /\ ( J e. I /\ ( A ` J ) = ( 0g ` W ) ) ) -> -. A LIndF W ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ
    cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW clindf wbr cJ cA cfv cA cA
    cdm cJ csn cdif cima cW clspn cfv cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a
    cJ cA cfv cA cA cdm cJ csn cdif cima cW clspn cfv cfv wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cA cW clindf wbr simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa w3a cJ cA cfv cW c0g cfv cA cA cdm cJ csn cdif cima cW
    clspn cfv cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa cJ cA cfv cW c0g cfv wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g
    cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa simp3 syl cJ cI wcel cJ cA cfv cW c0g
    cfv wceq simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod
    wcel cA cA cdm cJ csn cdif cima cW clspn cfv cfv cW clss cfv wcel cW c0g
    cfv cA cA cdm cJ csn cdif cima cW clspn cfv cfv wcel cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf simp1 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod
    wcel cA cA cdm cJ csn cdif cima cW cbs cfv wss cA cA cdm cJ csn cdif cima
    cW clspn cfv cfv cW clss cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq
    wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa simp1
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr
    wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cA cdm cJ csn cdif
    cima cA crn cW cbs cfv cA cA cdm cJ csn cdif cima cA crn wss cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cA cA cdm cJ csn cdif imassrn a1i cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cI cW cbs cfv cA cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs
    cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa w3a id cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp3 syl syl frnd sstrd cW clss cfv cA cA cdm cJ
    csn cdif cima cW clspn cfv cW cbs cfv cW cW cbs cfv eqid cW clss cfv eqid
    cW clspn cfv eqid lspcl syl2anc cW clss cfv cA cA cdm cJ csn cdif cima cW
    clspn cfv cfv cW cW c0g cfv cW c0g cfv eqid cW clss cfv eqid lss0cl
    syl2anc eqeltrd syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW
    clindf wbr wa cW clmod wcel cW csca cfv cnzr wcel wa cA cW clindf wbr cJ
    cA cdm wcel cJ cA cfv cA cA cdm cJ csn cdif cima cW clspn cfv cfv wcel wn
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ
    cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW clindf wbr wa cW clmod wcel
    cW csca cfv cnzr wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW
    clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW clindf wbr simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel
    cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa simp1 syl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp1 syl syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a
    cW csca cfv cnzr wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW
    clindf wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cW csca cfv cnzr wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g
    cfv wceq wa w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa simp2 syl syl
    jca cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr
    wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW clindf wbr simpr cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI
    wcel cJ cA cfv cW c0g cfv wceq wa w3a cA cW clindf wbr wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa w3a cJ cA cdm wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa w3a cA cW clindf wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa
    w3a cJ cI cA cdm cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa cJ cI wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa
    w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr
    wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a id cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA
    cfv cW c0g cfv wceq wa simp3 syl cJ cI wcel cJ cA cfv cW c0g cfv wceq
    simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cI cW cbs cfv cA wf
    cA cdm cI wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW
    c0g cfv wceq wa w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa w3a cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv
    wceq wa w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca
    cfv cnzr wcel cJ cI wcel cJ cA cfv cW c0g cfv wceq wa simp1 syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cI cW cbs cfv cA wf cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp3 syl
    syl cI cW cbs cfv cA fdm syl eleqtrrd syl cJ cA cW clspn cfv cW csca cfv
    cW cW clspn cfv eqid cW csca cfv eqid lindfind2 syl3anc pm2.65da
  $.
$}
${
  $( GOD1TEXT:221364:221848 $)
  gd-distinct-zero-and-nonzero-vector-form-dependent-family $p |- ( ( ( W e.
    LMod /\ ( Scalar ` W ) e. NzRing /\ X e. ( Base ` W ) ) /\ X =/= ( 0g ` W
    ) ) -> ( X =/= ( 0g ` W ) /\ ( _I |` { ( 0g ` W ) , X } ) : { ( 0g ` W ) ,
    X } -1-1-> ( Base ` W ) /\ -. ( _I |` { ( 0g ` W ) , X } ) LIndF W ) ) $=
    cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv
    wne wa cX cW c0g cfv wne cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX
    cpr cres wf1 cid cW c0g cfv cX cpr cres cW clindf wbr wn cW clmod wcel cW
    csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne simpr cW clmod
    wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW
    c0g cfv cX cpr cW c0g cfv cX cpr cid cW c0g cfv cX cpr cres wf1 cW c0g cfv
    cX cpr cW cbs cfv wss cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr
    cres wf1 cW c0g cfv cX cpr cW c0g cfv cX cpr cid cW c0g cfv cX cpr cres
    wf1 cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g
    cfv wne wa cW c0g cfv cX cpr cW c0g cfv cX cpr cid cW c0g cfv cX cpr cres
    wf1o cW c0g cfv cX cpr cW c0g cfv cX cpr cid cW c0g cfv cX cpr cres wf1 cW
    c0g cfv cX cpr f1oi cW c0g cfv cX cpr cW c0g cfv cX cpr cid cW c0g cfv cX
    cpr cres f1of1 ax-mp a1i cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel w3a cX cW c0g cfv wne wa cW c0g cfv cW cbs cfv wcel cX cW cbs cfv
    wcel cW c0g cfv cX cpr cW cbs cfv wss cW clmod wcel cW csca cfv cnzr wcel
    cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW cgrp wcel cW c0g cfv cW cbs
    cfv wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW
    c0g cfv wne wa cW clmod wcel cW cgrp wcel cW clmod wcel cW csca cfv cnzr
    wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW csca cfv
    cnzr wcel cX cW cbs cfv wcel w3a cW clmod wcel cW clmod wcel cW csca cfv
    cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne simpl cW clmod wcel cW
    csca cfv cnzr wcel cX cW cbs cfv wcel simp1 syl cW lmodgrp syl cW cbs cfv
    cW cW c0g cfv cW cbs cfv eqid cW c0g cfv eqid grpidcl syl cW clmod wcel cW
    csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW clmod
    wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW cbs cfv wcel cW
    clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne
    simpl cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel simp3 syl cW
    c0g cfv cX cW cbs cfv prssi syl2anc cW c0g cfv cX cpr cW c0g cfv cX cpr cW
    cbs cfv cid cW c0g cfv cX cpr cres f1ss syl2anc cW clmod wcel cW csca cfv
    cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW c0g
    cfv cX cpr cvv wcel cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr
    cres wf w3a cW csca cfv cnzr wcel cW c0g cfv cW c0g cfv cX cpr wcel cW c0g
    cfv cid cW c0g cfv cX cpr cres cfv cW c0g cfv wceq wa w3a cid cW c0g cfv
    cX cpr cres cW clindf wbr wn cW clmod wcel cW csca cfv cnzr wcel cX cW cbs
    cfv wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW c0g cfv cX cpr cvv wcel
    cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr cres wf w3a cW csca cfv
    cnzr wcel cW c0g cfv cW c0g cfv cX cpr wcel cW c0g cfv cid cW c0g cfv cX
    cpr cres cfv cW c0g cfv wceq wa cW clmod wcel cW csca cfv cnzr wcel cX cW
    cbs cfv wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW c0g cfv cX cpr cvv
    wcel cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr cres wf cW clmod
    wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW
    clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cW clmod wcel cW
    clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne
    simpl cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel simp1 syl cW
    c0g cfv cX cpr cvv wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel w3a cX cW c0g cfv wne wa cW c0g cfv cX prex a1i cW clmod wcel cW csca
    cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW c0g cfv cX
    cpr cW cbs cfv cid cW c0g cfv cX cpr cres wf1 cW c0g cfv cX cpr cW cbs cfv
    cid cW c0g cfv cX cpr cres wf cW clmod wcel cW csca cfv cnzr wcel cX cW
    cbs cfv wcel w3a cX cW c0g cfv wne wa cW c0g cfv cX cpr cW c0g cfv cX cpr
    cid cW c0g cfv cX cpr cres wf1 cW c0g cfv cX cpr cW cbs cfv wss cW c0g cfv
    cX cpr cW cbs cfv cid cW c0g cfv cX cpr cres wf1 cW c0g cfv cX cpr cW c0g
    cfv cX cpr cid cW c0g cfv cX cpr cres wf1 cW clmod wcel cW csca cfv cnzr
    wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW c0g cfv cX cpr cW c0g
    cfv cX cpr cid cW c0g cfv cX cpr cres wf1o cW c0g cfv cX cpr cW c0g cfv cX
    cpr cid cW c0g cfv cX cpr cres wf1 cW c0g cfv cX cpr f1oi cW c0g cfv cX
    cpr cW c0g cfv cX cpr cid cW c0g cfv cX cpr cres f1of1 ax-mp a1i cW clmod
    wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW
    c0g cfv cW cbs cfv wcel cX cW cbs cfv wcel cW c0g cfv cX cpr cW cbs cfv
    wss cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g
    cfv wne wa cW cgrp wcel cW c0g cfv cW cbs cfv wcel cW clmod wcel cW csca
    cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW
    cgrp wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW
    c0g cfv wne wa cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a
    cW clmod wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a
    cX cW c0g cfv wne simpl cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel simp1 syl cW lmodgrp syl cW cbs cfv cW cW c0g cfv cW cbs cfv eqid cW
    c0g cfv eqid grpidcl syl cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel w3a cX cW c0g cfv wne wa cW clmod wcel cW csca cfv cnzr wcel cX cW
    cbs cfv wcel w3a cX cW cbs cfv wcel cW clmod wcel cW csca cfv cnzr wcel cX
    cW cbs cfv wcel w3a cX cW c0g cfv wne simpl cW clmod wcel cW csca cfv cnzr
    wcel cX cW cbs cfv wcel simp3 syl cW c0g cfv cX cW cbs cfv prssi syl2anc
    cW c0g cfv cX cpr cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr cres
    f1ss syl2anc cW c0g cfv cX cpr cW cbs cfv cid cW c0g cfv cX cpr cres f1f
    syl 3jca cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW
    c0g cfv wne wa cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a
    cW csca cfv cnzr wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel w3a cX cW c0g cfv wne simpl cW clmod wcel cW csca cfv cnzr wcel cX cW
    cbs cfv wcel simp2 syl cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv
    wcel w3a cX cW c0g cfv wne wa cW c0g cfv cW c0g cfv cX cpr wcel cW c0g cfv
    cid cW c0g cfv cX cpr cres cfv cW c0g cfv wceq cW c0g cfv cW c0g cfv cX
    cpr wcel cW clmod wcel cW csca cfv cnzr wcel cX cW cbs cfv wcel w3a cX cW
    c0g cfv wne wa cW c0g cfv cX cW c0g fvex prid1 a1i cW c0g cfv cid cW c0g
    cfv cX cpr cres cfv cW c0g cfv wceq cW clmod wcel cW csca cfv cnzr wcel cX
    cW cbs cfv wcel w3a cX cW c0g cfv wne wa cW c0g cfv cW c0g cfv cX cpr wcel
    cW c0g cfv cid cW c0g cfv cX cpr cres cfv cW c0g cfv wceq cW c0g cfv cX cW
    c0g fvex prid1 cW c0g cfv cX cpr cW c0g cfv fvresi ax-mp a1i jca 3jca cid
    cW c0g cfv cX cpr cres cW c0g cfv cX cpr cW c0g cfv cW
    gd-vector-family-containing-zero-is-dependent-over-nonzero-ring syl 3jca
  $.
$}

${
  $( GOD1TEXT:225717:226070 $)
  gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    $p |- ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ( A LIndF
    W /\ ( ( LSpan ` W ) ` ran A ) = ( Base ` W ) ) <-> GodLinearEval ( W , I
    , A ) : ( Base ` ( ( Scalar ` W ) freeLMod I ) ) -1-1-onto-> ( Base ` W )
    ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1 cA cI cW cgd-lineval crn cW cbs cfv wceq wa
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA crn cW
    clspn cfv cfv cW cbs cfv wceq cA cI cW cgd-lineval crn cW cbs cfv wceq cA
    cI cW gd-independent-family-has-injective-coefficient-evaluation cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cA cI cW
    cgd-lineval crn cW cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv cfv cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family eqcomd eqeq1d anbi12d
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA cI cW
    cgd-lineval crn cW cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval dff1o5 a1i bitr4d
  $.
$}
${
  $( GOD1TEXT:234289:234959 $)
  $d h j s w z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j X $.
  $d s W $.
  $d s I $.
  $d s A $.
  $d s U $.
  $d s X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-basis-iff-every-vector-has-unique-finitely-supported-coefficients $p |- (
    ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ( A LIndF W /\ ( (
    LSpan ` W ) ` ran A ) = ( Base ` W ) ) <-> A. w e. ( Base ` W ) E! z e. (
    Base ` ( ( Scalar ` W ) freeLMod I ) ) w = ( W gsum ( z oF ( .s ` W ) A )
    ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu
    co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1 cA cI cW cgd-lineval crn cW cbs cfv wceq wa
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA crn cW
    clspn cfv cfv cW cbs cfv wceq cA cI cW cgd-lineval crn cW cbs cfv wceq cA
    cI cW gd-independent-family-has-injective-coefficient-evaluation cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cA cI cW
    cgd-lineval crn cW cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv cfv cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family eqcomd eqeq1d anbi12d
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA cI cW
    cgd-lineval crn cW cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval dff1o5 a1i bitr4d cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o wa cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs
    cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw
    cW cbs cfv wral wa vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1o wa cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW
    cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw
    cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o simpr cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel
    vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof
    co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    wa wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o simpl cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu vw cW cbs cfv wral wa wb cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vz vw cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz
    cv cA cW cvsca cfv cof co cgsu co cA cI cW cgd-lineval vz cA cI cW
    df-gd-lineval f1ompt a1i syl mpbid cW vz cv cA cW cvsca cfv cof co cgsu co
    cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA
    cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    vw cW cbs cfv wral simpr syl ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW vz cv cA cW
    cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs
    cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW vz cv cA cW cvsca cfv cof co cgsu
    co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co
    cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    cA cI cW gd-linear-evaluation-is-function-from-coefficients-to-vectors vz
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv cof co
    cgsu co cA cI cW cgd-lineval vz cA cI cW df-gd-lineval fmpt sylibr syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca
    cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs
    cfv wral simpr jca cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv
    cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca
    cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co
    wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa wb cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca
    cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs
    cfv wral simpl cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel
    vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof
    co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    wa wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vz vw cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv cof co cgsu co cA
    cI cW cgd-lineval vz cA cI cW df-gd-lineval f1ompt a1i syl mpbird ex
    impbid bitrd
  $.
$}
${
  $( GOD1TEXT:226978:227391 $)
  $d h j s w z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j X $.
  $d s W $.
  $d s I $.
  $d s A $.
  $d s U $.
  $d s X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-finite-family-is-basis-iff-every-vector-has-unique-full-tuple-of-coefficients
    $p |- ( ( W e. LMod /\ I e. Fin /\ A : I --> ( Base ` W ) ) -> ( ( A LIndF
    W /\ ( ( LSpan ` W ) ` ran A ) = ( Base ` W ) ) <-> A. w e. ( Base ` W )
    E! z e. ( ( Base ` ( Scalar ` W ) ) ^m I ) w = ( W gsum ( z oF ( .s ` W )
    A ) ) ) ) $=
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa vw cv cW vz cv cA cW cvsca cfv cof co
    cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral vw
    cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cbs cfv cI
    cmap co wreu vw cW cbs cfv wral cW clmod wcel cI cfn wcel cI cW cbs cfv cA
    wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa vw cv cW vz cv cA cW cvsca cfv
    cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv
    wral wb cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf simp1 syl cW clmod wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cI cfn wcel cI cvv wcel cW clmod wcel cI cfn wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW
    clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf simp2 syl cI cfn elex syl cW clmod wcel cI cfn
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a cI cW cbs cfv cA wf cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a
    id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp3 syl 3jca cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq
    vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1 cA cI cW cgd-lineval crn cW cbs cfv wceq wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA crn cW clspn cfv cfv cW cbs cfv
    wceq cA cI cW cgd-lineval crn cW cbs cfv wceq cA cI cW
    gd-independent-family-has-injective-coefficient-evaluation cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cA cI cW
    cgd-lineval crn cW cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv cfv cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family eqcomd eqeq1d anbi12d
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cA cI cW
    cgd-lineval crn cW cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval dff1o5 a1i bitr4d cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI
    cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o wa cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs
    cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw
    cW cbs cfv wral wa vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1o wa cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW
    cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw
    cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o simpr cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel
    vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof
    co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    wa wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o simpl cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu vw cW cbs cfv wral wa wb cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vz vw cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz
    cv cA cW cvsca cfv cof co cgsu co cA cI cW cgd-lineval vz cA cI cW
    df-gd-lineval f1ompt a1i syl mpbid cW vz cv cA cW cvsca cfv cof co cgsu co
    cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA
    cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu
    vw cW cbs cfv wral simpr syl ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm
    co cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW vz cv cA cW
    cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs
    cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wreu vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz
    cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW vz cv cA cW cvsca cfv cof co cgsu
    co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co
    cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    cA cI cW gd-linear-evaluation-is-function-from-coefficients-to-vectors vz
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv cof co
    cgsu co cA cI cW cgd-lineval vz cA cI cW df-gd-lineval fmpt sylibr syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca
    cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs
    cfv wral simpr jca cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv
    cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu vw cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca
    cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co
    wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral wa wb cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca
    cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs
    cfv wral simpl cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel
    vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof
    co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wreu vw cW cbs cfv wral
    wa wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vz vw cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv cof co cgsu co cA
    cI cW cgd-lineval vz cA cI cW df-gd-lineval f1ompt a1i syl mpbird ex
    impbid bitrd syl cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vw cv
    cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv wreu vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca
    cfv cbs cfv cI cmap co wreu vw cW cbs cfv cW clmod wcel cI cfn wcel cI cW
    cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vw cv
    cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv cW csca cfv cbs cfv cI cmap co cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs
    cfv cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a cI cfn wcel cW csca
    cfv cbs cfv cI cmap co cW csca cfv cI cfrlm co cbs cfv wceq cW clmod wcel
    cI cfn wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cfn wcel cI cW cbs
    cfv cA wf w3a cI cfn wcel cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf
    w3a id cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf simp2 syl cI cW
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqcomd
    cW clmod wcel cI cfn wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW
    cvsca cfv cof co cgsu co wceq biidd reueqbidv ralbidv bitrd
  $.
$}
${
  $( GOD1TEXT:225717:226070 $)
  $d s W $.
  gd-finitely-generated-free-module-has-a-finite-independent-spanning-set $p
    |- ( E. s e. ~P ( Base ` W ) ( s e. Fin /\ s e. ( LBasis ` W ) ) <-> E. s
    e. ~P ( Base ` W ) ( s e. Fin /\ ( s e. ( LIndS ` W ) /\ ( ( LSpan ` W ) `
    s ) = ( Base ` W ) ) ) ) $=
    vs cv cfn wcel vs cv cW clbs cfv wcel wa vs cv cfn wcel vs cv cW clinds
    cfv wcel vs cv cW clspn cfv cfv cW cbs cfv wceq wa wa vs cW cbs cfv cpw vs
    cv cW clbs cfv wcel vs cv cW clinds cfv wcel vs cv cW clspn cfv cfv cW cbs
    cfv wceq wa vs cv cfn wcel cW cbs cfv cW clbs cfv cW clspn cfv cW vs cv cW
    cbs cfv eqid cW clbs cfv eqid cW clspn cfv eqid islbs4 anbi2i rexbii
  $.
$}

${
  $( GOD1TEXT:227391:227776 $)
  gd-basis-coordinate-tuple-map-is-inverse-linear-homomorphism $p |- ( ( ( W
    e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan
    ` W ) ` ran A ) = ( Base ` W ) ) ) -> `' GodLinearEval ( W , I , A ) e. (
    W LMHom ( ( Scalar ` W ) freeLMod I ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid
  $.
$}
${
  $( GOD1TEXT:227391:227776 $)
  gd-basis-coordinate-tuple-map-is-function-to-coefficient-carrier $p |- ( ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( (
    LSpan ` W ) ` ran A ) = ( Base ` W ) ) ) -> `' GodLinearEval ( W , I , A )
    : ( Base ` W ) --> ( Base ` ( ( Scalar ` W ) freeLMod I ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval ccnv cW cW
    csca cfv cI cfrlm co clmhm co wcel cW cbs cfv cW csca cfv cI cfrlm co cbs
    cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cA cI
    cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpr cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o wb cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl
  $.
$}
${
  $( GOD1TEXT:227391:227776 $)
  gd-basis-coefficient-tuple-reconstructs-the-original-vector $p |- ( ( ( ( W
    e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan
    ` W ) ` ran A ) = ( Base ` W ) ) ) /\ X e. ( Base ` W ) ) -> X = ( W gsum
    ( ( `' GodLinearEval ( W , I , A ) ` X ) oF ( .s ` W ) A ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cX cW cbs cfv wcel wa cX cA cI cW
    cgd-lineval ccnv cfv cA cI cW cgd-lineval cfv cX cW cX cA cI cW
    cgd-lineval ccnv cfv cA cW cvsca cfv cof co cgsu co cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cX cW cbs cfv wcel wa cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wf1o cX cW cbs cfv wcel cX cA cI cW
    cgd-lineval ccnv cfv cA cI cW cgd-lineval cfv cX wceq cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cX cW cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cX cW cbs cfv wcel simpl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpr cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o wb cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cX cW cbs cfv
    wcel simpr cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cX cA cI cW
    cgd-lineval f1ocnvfv2 syl2anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cX
    cW cbs cfv wcel wa cX cA cI cW cgd-lineval ccnv cfv cW csca cfv cI cfrlm
    co cbs cfv wcel cX cA cI cW cgd-lineval ccnv cfv cA cI cW cgd-lineval cfv
    cW cX cA cI cW cgd-lineval ccnv cfv cA cW cvsca cfv cof co cgsu co wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cX cW cbs cfv wcel wa cW cbs cfv cW
    csca cfv cI cfrlm co cbs cfv cX cA cI cW cgd-lineval ccnv cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cX cW cbs cfv wcel wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa wa cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval
    ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cX cW cbs cfv wcel simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval ccnv cW cW csca
    cfv cI cfrlm co clmhm co wcel cW cbs cfv cW csca cfv cI cfrlm co cbs cfv
    cA cI cW cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cA cI cW
    cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA
    crn cW clspn cfv cfv cW cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cX cW cbs cfv wcel simpr ffvelcdmd cA cX cA cI cW cgd-lineval ccnv cfv
    cI cW gd-linear-evaluation-value-is-sum-of-scalar-multiples syl eqtr3d
  $.
$}
${
  $( GOD1TEXT:227391:227776 $)
  $d h W $.
  $d h I $.
  $d h A $.
  $d h J $.
  gd-each-basis-coordinate-is-a-function-from-vectors-to-scalars $p |- ( ( ( (
    W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( (
    LSpan ` W ) ` ran A ) = ( Base ` W ) ) ) /\ J e. I ) -> ( h e. ( Base ` W
    ) |-> ( ( `' GodLinearEval ( W , I , A ) ` h ) ` J ) ) : ( Base ` W ) -->
    ( Base ` ( Scalar ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa vh cW cbs cfv cJ vh
    cv cA cI cW cgd-lineval ccnv cfv cfv cW csca cfv cbs cfv vh cW cbs cfv cJ
    vh cv cA cI cW cgd-lineval ccnv cfv cfv cmpt cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa wa cJ cI wcel wa vh cv cW cbs cfv wcel wa cI cW csca cfv cbs cfv
    cJ vh cv cA cI cW cgd-lineval ccnv cfv cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa vh cv cW cbs cfv wcel wa cI cvv wcel vh cv cA cI cW
    cgd-lineval ccnv cfv cW csca cfv cI cfrlm co cbs cfv wcel cI cW csca cfv
    cbs cfv vh cv cA cI cW cgd-lineval ccnv cfv wf cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa wa cJ cI wcel wa vh cv cW cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ
    cI wcel vh cv cW cbs cfv wcel simpll cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf simp2 syl syl syl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa vh cv cW cbs cfv wcel wa cW cbs cfv cW csca cfv cI
    cfrlm co cbs cfv vh cv cA cI cW cgd-lineval ccnv cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa wa cJ cI wcel wa vh cv cW cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cA cI cW
    cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel vh
    cv cW cbs cfv wcel simpll cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI
    cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW cbs cfv cW
    csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co
    clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa vh cv cW cbs cfv wcel simpr ffvelcdmd cW csca cfv cI
    cfrlm co cbs cfv cW csca cfv cW csca cfv cI cfrlm co cI cW csca cfv cbs
    cfv cvv vh cv cA cI cW cgd-lineval ccnv cfv cW csca cfv cI cfrlm co eqid
    cW csca cfv cbs cfv eqid cW csca cfv cI cfrlm co cbs cfv eqid frlmbasf
    syl2anc cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel vh cv cW cbs cfv
    wcel simplr ffvelcdmd vh cW cbs cfv cJ vh cv cA cI cW cgd-lineval ccnv cfv
    cfv cmpt eqid fmptd
  $.
$}
${
  $( GOD1TEXT:227391:227776 $)
  $d h W $.
  $d h I $.
  $d h A $.
  $d h J $.
  $d h X $.
  gd-basis-coordinate-function-selects-the-indexed-entry $p |- ( X e. ( Base `
    W ) -> ( ( h e. ( Base ` W ) |-> ( ( `' GodLinearEval ( W , I , A ) ` h )
    ` J ) ) ` X ) = ( ( `' GodLinearEval ( W , I , A ) ` X ) ` J ) ) $=
    vh cX cJ vh cv cA cI cW cgd-lineval ccnv cfv cfv cJ cX cA cI cW
    cgd-lineval ccnv cfv cfv cW cbs cfv vh cW cbs cfv cJ vh cv cA cI cW
    cgd-lineval ccnv cfv cfv cmpt vh cv cX wceq cJ vh cv cA cI cW cgd-lineval
    ccnv cfv cX cA cI cW cgd-lineval ccnv cfv vh cv cX cA cI cW cgd-lineval
    ccnv fveq2 fveq1d vh cW cbs cfv cJ vh cv cA cI cW cgd-lineval ccnv cfv cfv
    cmpt eqid cJ cX cA cI cW cgd-lineval ccnv cfv fvex fvmpt
  $.
$}
${
  $( GOD1PRF:227776:228076 $)
  gd-basis-vector-has-corresponding-unit-coefficient-tuple $p |- ( ( ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan `
    W ) ` ran A ) = ( Base ` W ) ) ) /\ J e. I ) -> ( `' GodLinearEval ( W , I
    , A ) ` ( A ` J ) ) = ( ( ( Scalar ` W ) unitVec I ) ` J ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cW csca cfv cI
    cuvc co cfv cA cI cW cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW
    cgd-lineval ccnv cfv cJ cW csca cfv cI cuvc co cfv wceq cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cJ cI wcel cJ cW csca cfv cI cuvc co cfv cA cI cW
    cgd-lineval cfv cJ cA cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ
    cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel simpr cA cI cJ cW
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cJ cW csca cfv cI cuvc co
    cfv cW csca cfv cI cfrlm co cbs cfv wcel cJ cW csca cfv cI cuvc co cfv cA
    cI cW cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW cgd-lineval ccnv
    cfv cJ cW csca cfv cI cuvc co cfv wceq wi cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA
    cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cI
    cW csca cfv cI cfrlm co cbs cfv cJ cW csca cfv cI cuvc co cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv crg wcel cI cvv wcel cI cW
    csca cfv cI cfrlm co cbs cfv cW csca cfv cI cuvc co wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW csca cfv crg
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp1 syl cW csca cfv cW cW csca cfv eqid lmodring syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl
    syl syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cW csca cfv cI cuvc co
    cI cvv cW csca cfv cI cfrlm co cW csca cfv cI cuvc co eqid cW csca cfv cI
    cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid uvcff syl2anc cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpr ffvelcdmd cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cJ cW csca cfv cI cuvc co cfv cJ cA cfv cA cI
    cW cgd-lineval f1ocnvfv syl2anc mpd
  $.
$}
${
  $( GOD1PRF:227776:228076 $)
  gd-coordinate-of-basis-vector-is-one-at-own-index $p |- ( ( ( ( W e. LMod /\
    I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan ` W ) `
    ran A ) = ( Base ` W ) ) ) /\ J e. I ) -> ( ( `' GodLinearEval ( W , I , A
    ) ` ( A ` J ) ) ` J ) = ( 1r ` ( Scalar ` W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cJ cA cfv cA cI cW
    cgd-lineval ccnv cfv cfv cJ cJ cW csca cfv cI cuvc co cfv cfv cW csca cfv
    cur cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cJ cA cfv
    cA cI cW cgd-lineval ccnv cfv cJ cW csca cfv cI cuvc co cfv cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cW csca cfv cI cuvc co cfv cA
    cI cW cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW cgd-lineval ccnv
    cfv cJ cW csca cfv cI cuvc co cfv wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI
    wcel cJ cW csca cfv cI cuvc co cfv cA cI cW cgd-lineval cfv cJ cA cfv wceq
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel simpr cA cI cJ cW
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cJ cW csca cfv cI cuvc co
    cfv cW csca cfv cI cfrlm co cbs cfv wcel cJ cW csca cfv cI cuvc co cfv cA
    cI cW cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW cgd-lineval ccnv
    cfv cJ cW csca cfv cI cuvc co cfv wceq wi cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA
    cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cI
    cW csca cfv cI cfrlm co cbs cfv cJ cW csca cfv cI cuvc co cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv crg wcel cI cvv wcel cI cW
    csca cfv cI cfrlm co cbs cfv cW csca cfv cI cuvc co wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW csca cfv crg
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp1 syl cW csca cfv cW cW csca cfv eqid lmodring syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl
    syl syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cW csca cfv cI cuvc co
    cI cvv cW csca cfv cI cfrlm co cW csca cfv cI cuvc co eqid cW csca cfv cI
    cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid uvcff syl2anc cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpr ffvelcdmd cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cJ cW csca cfv cI cuvc co cfv cJ cA cfv cA cI
    cW cgd-lineval f1ocnvfv syl2anc mpd fveq1d cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa cW csca cfv cW csca cfv cI cuvc co cW csca cfv cur cfv
    cI cJ cvv cvv cW csca cfv cI cuvc co eqid cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa cW csca fvexd cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI
    cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel simpr cW csca cfv cur cfv eqid uvcvv1
    eqtrd
  $.
$}
${
  $( GOD1PRF:227776:228076 $)
  gd-coordinate-of-basis-vector-is-zero-at-other-indices $p |- ( ( ( ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan `
    W ) ` ran A ) = ( Base ` W ) ) ) /\ J e. I ) /\ ( L e. I /\ J =/= L ) ) ->
    ( ( `' GodLinearEval ( W , I , A ) ` ( A ` J ) ) ` L ) = ( 0g ` ( Scalar `
    W ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne
    wa wa cL cJ cA cfv cA cI cW cgd-lineval ccnv cfv cfv cL cJ cW csca cfv cI
    cuvc co cfv cfv cW csca cfv c0g cfv cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cL cJ cA cfv cA cI cW
    cgd-lineval ccnv cfv cJ cW csca cfv cI cuvc co cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cA cfv cA cI cW cgd-lineval
    ccnv cfv cJ cW csca cfv cI cuvc co cfv wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cJ cW csca cfv cI cuvc co cfv cA cI cW
    cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW cgd-lineval ccnv cfv cJ
    cW csca cfv cI cuvc co cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ
    cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cJ cI wcel cJ
    cW csca cfv cI cuvc co cfv cA cI cW cgd-lineval cfv cJ cA cfv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa simpl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel simpr cA cI cJ cW
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cJ cW csca cfv cI cuvc co
    cfv cW csca cfv cI cfrlm co cbs cfv wcel cJ cW csca cfv cI cuvc co cfv cA
    cI cW cgd-lineval cfv cJ cA cfv wceq cJ cA cfv cA cI cW cgd-lineval ccnv
    cfv cJ cW csca cfv cI cuvc co cfv wceq wi cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA
    cI cW cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA
    cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cI
    cW csca cfv cI cfrlm co cbs cfv cJ cW csca cfv cI cuvc co cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW csca cfv crg wcel cI cvv wcel cI cW
    csca cfv cI cfrlm co cbs cfv cW csca cfv cI cuvc co wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv crg wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW csca cfv crg
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    simp1 syl cW csca cfv cW cW csca cfv eqid lmodring syl syl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl
    syl syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cW csca cfv cI cuvc co
    cI cvv cW csca cfv cI cfrlm co cW csca cfv cI cuvc co eqid cW csca cfv cI
    cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid uvcff syl2anc cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpr ffvelcdmd cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cJ cW csca cfv cI cuvc co cfv cJ cA cfv cA cI
    cW cgd-lineval f1ocnvfv syl2anc mpd syl fveq1d cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cW csca cfv cW
    csca cfv cI cuvc co cI cJ cL cvv cvv cW csca cfv c0g cfv cW csca cfv cI
    cuvc co eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cL
    cI wcel cJ cL wne wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel
    wa cW csca cfv cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel
    wa cL cI wcel cJ cL wne wa simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel wa cW csca fvexd syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ
    cI wcel wa cL cI wcel cJ cL wne wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel wa cL cI wcel cJ cL wne wa simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI
    cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl syl syl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cJ cI wcel cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel simpr syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cL cI wcel
    cJ cL wne wa cL cI wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel
    wa cL cI wcel cJ cL wne wa simpr cL cI wcel cJ cL wne simpl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel wa cL cI wcel cJ cL wne wa wa cL
    cI wcel cJ cL wne wa cJ cL wne cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ
    cI wcel wa cL cI wcel cJ cL wne wa simpr cL cI wcel cJ cL wne simpr syl cW
    csca cfv c0g cfv eqid uvcvv0 eqtrd
  $.
$}
${
  $( GOD1PRF:228076:228569 $)
  gd-basis-coordinate-of-vector-sum-is-sum-of-coordinates $p |- ( ( ( ( W e.
    LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W /\ ( ( LSpan `
    W ) ` ran A ) = ( Base ` W ) ) ) /\ ( J e. I /\ X e. ( Base ` W ) /\ Y e.
    ( Base ` W ) ) ) -> ( ( `' GodLinearEval ( W , I , A ) ` ( X ( +g ` W ) Y
    ) ) ` J ) = ( ( ( `' GodLinearEval ( W , I , A ) ` X ) ` J ) ( +g ` (
    Scalar ` W ) ) ( ( `' GodLinearEval ( W , I , A ) ` Y ) ` J ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a wa cJ cX cY cW cplusg cfv co cA cI cW cgd-lineval ccnv
    cfv cfv cJ cX cA cI cW cgd-lineval ccnv cfv cY cA cI cW cgd-lineval ccnv
    cfv cW csca cfv cI cfrlm co cplusg cfv co cfv cJ cX cA cI cW cgd-lineval
    ccnv cfv cfv cJ cY cA cI cW cgd-lineval ccnv cfv cfv cW csca cfv cplusg
    cfv co cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv
    wcel cY cW cbs cfv wcel w3a wa cJ cX cY cW cplusg cfv co cA cI cW
    cgd-lineval ccnv cfv cX cA cI cW cgd-lineval ccnv cfv cY cA cI cW
    cgd-lineval ccnv cfv cW csca cfv cI cfrlm co cplusg cfv co cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel
    w3a wa cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co cghm co wcel
    cX cW cbs cfv wcel cY cW cbs cfv wcel cX cY cW cplusg cfv co cA cI cW
    cgd-lineval ccnv cfv cX cA cI cW cgd-lineval ccnv cfv cY cA cI cW
    cgd-lineval ccnv cfv cW csca cfv cI cfrlm co cplusg cfv co wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv
    wcel w3a wa cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co
    wcel cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co cghm co wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW
    cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW
    csca cfv cI cfrlm co clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid syl cW cW csca cfv cI cfrlm co cA cI cW cgd-lineval ccnv
    lmghm syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv
    wcel cY cW cbs cfv wcel w3a wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv
    wcel w3a cX cW cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a simpr cJ cI wcel cX cW cbs
    cfv wcel cY cW cbs cfv wcel simp2 syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a wa cJ cI wcel cX
    cW cbs cfv wcel cY cW cbs cfv wcel w3a cY cW cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    simpr cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel simp3 syl cW cplusg
    cfv cW csca cfv cI cfrlm co cplusg cfv cW cW csca cfv cI cfrlm co cX cA cI
    cW cgd-lineval ccnv cY cW cbs cfv cW cbs cfv eqid cW cplusg cfv eqid cW
    csca cfv cI cfrlm co cplusg cfv eqid ghmlin syl3anc fveq1d cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel
    w3a wa cW csca cfv cI cfrlm co cbs cfv cW csca cfv cplusg cfv cW csca cfv
    cI cfrlm co cplusg cfv cW csca cfv cW csca cfv cI cfrlm co cI cJ cvv cvv
    cX cA cI cW cgd-lineval ccnv cfv cY cA cI cW cgd-lineval ccnv cfv cW csca
    cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs cfv eqid cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    wa cW csca fvexd cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW
    cbs cfv wcel cY cW cbs cfv wcel w3a wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW
    cbs cfv wcel cY cW cbs cfv wcel w3a simpl cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa simpl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cI cvv
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf simp2 syl syl syl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a wa cW
    cbs cfv cW csca cfv cI cfrlm co cbs cfv cX cA cI cW cgd-lineval ccnv cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW cbs cfv cW
    csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval ccnv cW
    cW csca cfv cI cfrlm co clmhm co wcel cW cbs cfv cW csca cfv cI cfrlm co
    cbs cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cA
    cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cA cW clindf wbr cA crn cW clspn cfv cfv cW
    cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpr cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o wb cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a wa cJ cI wcel cX
    cW cbs cfv wcel cY cW cbs cfv wcel w3a cX cW cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    simpr cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel simp2 syl ffvelcdmd
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a wa cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cY cA cI cW
    cgd-lineval ccnv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW
    cbs cfv wcel cY cW cbs cfv wcel w3a wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval ccnv wf
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW
    cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW cbs cfv cW
    csca cfv cI cfrlm co cbs cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co
    clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a wa cJ cI wcel cX
    cW cbs cfv wcel cY cW cbs cfv wcel w3a cY cW cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    simpr cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel simp3 syl ffvelcdmd
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv wcel cY cW
    cbs cfv wcel w3a wa cJ cI wcel cX cW cbs cfv wcel cY cW cbs cfv wcel w3a
    cJ cI wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cX cW cbs cfv
    wcel cY cW cbs cfv wcel w3a simpr cJ cI wcel cX cW cbs cfv wcel cY cW cbs
    cfv wcel simp1 syl cW csca cfv cplusg cfv eqid cW csca cfv cI cfrlm co
    cplusg cfv eqid frlmvplusgvalc eqtrd
  $.
$}
${
  $( GOD1PRF:228076:228569 $)
  gd-basis-coordinate-of-scaled-vector-is-left-scalar-product-of-coordinate $p
    |- ( ( ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) /\ ( A LIndF W
    /\ ( ( LSpan ` W ) ` ran A ) = ( Base ` W ) ) ) /\ ( J e. I /\ Q e. ( Base
    ` ( Scalar ` W ) ) /\ X e. ( Base ` W ) ) ) -> ( ( `' GodLinearEval ( W ,
    I , A ) ` ( Q ( .s ` W ) X ) ) ` J ) = ( Q ( .r ` ( Scalar ` W ) ) ( ( `'
    GodLinearEval ( W , I , A ) ` X ) ` J ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv
    wcel cX cW cbs cfv wcel w3a wa cJ cQ cX cW cvsca cfv co cA cI cW
    cgd-lineval ccnv cfv cfv cJ cQ cX cA cI cW cgd-lineval ccnv cfv cW csca
    cfv cI cfrlm co cvsca cfv co cfv cQ cJ cX cA cI cW cgd-lineval ccnv cfv
    cfv cW csca cfv cmulr cfv co cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cQ cX cW
    cvsca cfv co cA cI cW cgd-lineval ccnv cfv cQ cX cA cI cW cgd-lineval ccnv
    cfv cW csca cfv cI cfrlm co cvsca cfv co cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cA
    cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cQ cW csca
    cfv cbs cfv wcel cX cW cbs cfv wcel cQ cX cW cvsca cfv co cA cI cW
    cgd-lineval ccnv cfv cQ cX cA cI cW cgd-lineval ccnv cfv cW csca cfv cI
    cfrlm co cvsca cfv co wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI
    wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval ccnv cW cW csca cfv cI
    cfrlm co clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel
    cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv cI cfrlm co
    clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wf1o cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ
    cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cI wcel cQ cW csca
    cfv cbs cfv wcel cX cW cbs cfv wcel w3a cQ cW csca cfv cbs cfv wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel
    cX cW cbs cfv wcel w3a simpr cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW
    cbs cfv wcel simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel
    cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cI wcel cQ cW
    csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a cX cW cbs cfv wcel cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW
    cbs cfv wcel w3a simpr cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs
    cfv wcel simp3 syl cW csca cfv cbs cfv cW cW csca cfv cI cfrlm co cW cvsca
    cfv cW csca cfv cI cfrlm co cvsca cfv cW cbs cfv cA cI cW cgd-lineval ccnv
    cW csca cfv cQ cX cW csca cfv eqid cW csca cfv cbs cfv eqid cW cbs cfv
    eqid cW cvsca cfv eqid cW csca cfv cI cfrlm co cvsca cfv eqid lmhmlin
    syl3anc fveq1d cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW
    csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cQ cW csca cfv cI cfrlm co
    cbs cfv cW csca cfv cW csca cfv cI cfrlm co cvsca cfv cW csca cfv cmulr
    cfv cI cJ cW csca cfv cbs cfv cvv cX cA cI cW cgd-lineval ccnv cfv cW csca
    cfv cI cfrlm co cW csca cfv cI cfrlm co eqid cW csca cfv cI cfrlm co cbs
    cfv eqid cW csca cfv cbs cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn
    cfv cfv cW cbs cfv wceq wa wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a simpl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a id cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp2 syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv
    cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cI wcel cQ cW csca cfv cbs cfv
    wcel cX cW cbs cfv wcel w3a cQ cW csca cfv cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv
    wcel w3a simpr cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel
    simp2 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca
    cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cW cbs cfv cW csca cfv cI cfrlm
    co cbs cfv cX cA cI cW cgd-lineval ccnv cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq
    wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cW cbs cfv cW csca cfv cI cfrlm co cbs
    cfv cA cI cW cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa
    cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval ccnv cW cW csca
    cfv cI cfrlm co clmhm co wcel cW cbs cfv cW csca cfv cI cfrlm co cbs cfv
    cA cI cW cgd-lineval ccnv wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1o cA cI cW
    cgd-lineval ccnv cW cW csca cfv cI cfrlm co clmhm co wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv
    cW cbs cfv wceq wa wa cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wf1o cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA
    crn cW clspn cfv cfv cW cbs cfv wceq wa simpr cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1o wb cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa simpl cA cI cW
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf1o cA cI cW cgd-lineval ccnv cW cW csca cfv
    cI cfrlm co clmhm co wcel wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW
    csca cfv cI cfrlm co cW clmhm co wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    simpl cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism syl cW
    csca cfv cI cfrlm co cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cW csca cfv cI cfrlm co cbs cfv eqid cW cbs cfv eqid
    lmhmf1o syl mpbid cW cbs cfv cW csca cfv cI cfrlm co cbs cfv cW cW csca
    cfv cI cfrlm co cA cI cW cgd-lineval ccnv cW cbs cfv eqid cW csca cfv cI
    cfrlm co cbs cfv eqid lmhmf syl syl cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cI
    wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a cX cW cbs cfv wcel
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn
    cW clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv
    wcel cX cW cbs cfv wcel w3a simpr cJ cI wcel cQ cW csca cfv cbs cfv wcel
    cX cW cbs cfv wcel simp3 syl ffvelcdmd cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr cA crn cW clspn cfv cfv cW cbs cfv wceq wa
    wa cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a wa cJ cI
    wcel cQ cW csca cfv cbs cfv wcel cX cW cbs cfv wcel w3a cJ cI wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr cA crn cW
    clspn cfv cfv cW cbs cfv wceq wa wa cJ cI wcel cQ cW csca cfv cbs cfv wcel
    cX cW cbs cfv wcel w3a simpr cJ cI wcel cQ cW csca cfv cbs cfv wcel cX cW
    cbs cfv wcel simp1 syl cW csca cfv cI cfrlm co cvsca cfv eqid cW csca cfv
    cmulr cfv eqid frlmvscaval eqtrd
  $.
$}

${
  $( GOD1TEXT:226070:226978 $)
  $d h j s w z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j X $.
  $d s W $.
  $d s I $.
  $d s A $.
  $d s U $.
  $d s X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-generating-family-gives-at-least-one-coefficient-tuple-for-every-vector
    $p |- ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( ( ( LSpan
    ` W ) ` ran A ) = ( Base ` W ) <-> A. w e. ( Base ` W ) E. z e. ( Base ` (
    ( Scalar ` W ) freeLMod I ) ) w = ( W gsum ( z oF ( .s ` W ) A ) ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv
    cW cbs cfv wceq cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wfo vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs
    cfv wceq cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wfo cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv
    cfv cW cbs cfv wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wfo cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf cA cI cW cgd-lineval crn cW cbs cfv wceq wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv
    wceq wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf
    cA cI cW cgd-lineval crn cW cbs cfv wceq cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wf cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA crn cW clspn cfv cfv cW cbs cfv wceq simpl cA cI cW
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs
    cfv wceq wa cA crn cW clspn cfv cfv cW cbs cfv wceq cA cI cW cgd-lineval
    crn cW cbs cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    crn cW clspn cfv cfv cW cbs cfv wceq simpr cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv
    wceq cA cI cW cgd-lineval crn cW cbs cfv wceq wb cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cA
    cI cW cgd-lineval crn cW cbs cfv cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv cfv cA cI cW
    gd-range-of-linear-evaluation-is-span-of-the-family eqcomd eqeq1d syl
    mpbid jca cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wfo cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cA
    cI cW cgd-lineval crn cW cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq wa cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval dffo2 a1i mpbird
    ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo cA crn cW clspn cfv cfv cW
    cbs cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv
    cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo wa cA crn cW clspn
    cfv cfv cW cbs cfv wceq cA cI cW cgd-lineval crn cW cbs cfv wceq cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wfo wa cW csca cfv cI cfrlm co cbs cfv cW
    cbs cfv cA cI cW cgd-lineval wf cA cI cW cgd-lineval crn cW cbs cfv wceq
    wa cA cI cW cgd-lineval crn cW cbs cfv wceq cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wfo wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wfo cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wf cA cI cW cgd-lineval crn cW cbs cfv wceq wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cA cI cW cgd-lineval wfo simpr cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wfo wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cA cI cW cgd-lineval crn cW
    cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo simpl cW
    csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo cW csca
    cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cA cI cW
    cgd-lineval crn cW cbs cfv wceq wa wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval dffo2 a1i syl mpbid cW csca cfv cI cfrlm co cbs cfv cW cbs cfv
    cA cI cW cgd-lineval wf cA cI cW cgd-lineval crn cW cbs cfv wceq simpr syl
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co
    cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA crn cW clspn cfv cfv cW cbs cfv wceq cA cI cW
    cgd-lineval crn cW cbs cfv wceq wb cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wfo simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA crn cW
    clspn cfv cfv cA cI cW cgd-lineval crn cW cbs cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval crn cA crn cW clspn cfv
    cfv cA cI cW gd-range-of-linear-evaluation-is-span-of-the-family eqcomd
    eqeq1d syl mpbird ex impbid cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo vw
    cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv wrex vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo
    vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm
    co cbs cfv wrex vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval
    wfo wa cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca
    cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co
    wceq vz cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa vw cv
    cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co
    cbs cfv wrex vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo
    wa cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wfo cW
    vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI
    cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq
    vz cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wfo simpr cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wfo cW vz cv cA cW cvsca cfv cof co cgsu
    co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv
    cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv
    wrex vw cW cbs cfv wral wa vz vw cW csca cfv cI cfrlm co cbs cfv cW cbs
    cfv cW vz cv cA cW cvsca cfv cof co cgsu co cA cI cW cgd-lineval vz cA cI
    cW df-gd-lineval fompt biimpi syl cW vz cv cA cW cvsca cfv cof co cgsu co
    cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA
    cW cvsca cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wrex
    vw cW cbs cfv wral simpr syl ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wrex vw cW cbs cfv wral cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wfo cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa cW vz cv cA cW
    cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs
    cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wfo cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW
    csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa cW vz cv cA cW
    cvsca cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs
    cfv wral vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz cW csca cfv
    cI cfrlm co cbs cfv wrex vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co cgsu co wceq vz
    cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cW vz cv cA cW cvsca cfv cof co cgsu
    co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca cfv cof co
    cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf cW vz cv cA cW cvsca
    cfv cof co cgsu co cW cbs cfv wcel vz cW csca cfv cI cfrlm co cbs cfv wral
    cA cI cW gd-linear-evaluation-is-function-from-coefficients-to-vectors vz
    cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv cof co
    cgsu co cA cI cW cgd-lineval vz cA cI cW df-gd-lineval fmpt sylibr syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vw cv cW vz cv cA cW cvsca
    cfv cof co cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs
    cfv wral simpr jca cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cA cI cW
    cgd-lineval wfo cW vz cv cA cW cvsca cfv cof co cgsu co cW cbs cfv wcel vz
    cW csca cfv cI cfrlm co cbs cfv wral vw cv cW vz cv cA cW cvsca cfv cof co
    cgsu co wceq vz cW csca cfv cI cfrlm co cbs cfv wrex vw cW cbs cfv wral wa
    vz vw cW csca cfv cI cfrlm co cbs cfv cW cbs cfv cW vz cv cA cW cvsca cfv
    cof co cgsu co cA cI cW cgd-lineval vz cA cI cW df-gd-lineval fompt
    biimpri syl ex impbid bitrd
  $.
$}
${
  $( GOD1TEXT:226070:226978 $)
  $d h j s w z $.
  $d h W $.
  $d h I $.
  $d h A $.
  $d h U $.
  $d h X $.
  $d j W $.
  $d j I $.
  $d j A $.
  $d j U $.
  $d j X $.
  $d s W $.
  $d s I $.
  $d s A $.
  $d s U $.
  $d s X $.
  $d w W $.
  $d w I $.
  $d w A $.
  $d w U $.
  $d w X $.
  $d z W $.
  $d z I $.
  $d z A $.
  $d z U $.
  $d z X $.
  gd-independent-family-gives-at-most-one-coefficient-tuple-for-every-vector
    $p |- ( ( W e. LMod /\ I e. _V /\ A : I --> ( Base ` W ) ) -> ( A LIndF W
    <-> A. w e. ( Base ` W ) E* h e. ( Base ` ( ( Scalar ` W ) freeLMod I ) )
    ( GodLinearEval ( W , I , A ) ` h ) = w ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr vh cv
    cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv
    wrmo vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr wa vh cv cA cI cW cgd-lineval cfv vw
    cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI cW
    cgd-lineval cfv vw cv wceq wa vh cv vj cv wceq wi vj cW csca cfv cI cfrlm
    co cbs cfv wral vh cW csca cfv cI cfrlm co cbs cfv wral vh cv cA cI cW
    cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv
    cW cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI
    cW cgd-lineval cfv vw cv wceq wa vh cv vj cv wceq wi vj cW csca cfv cI
    cfrlm co cbs cfv wral vh cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel
    wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq wa vh
    cv vj cv wceq wi vj cW csca cfv cI cfrlm co cbs cfv cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI
    cW cgd-lineval cfv vw cv wceq wa vh cv vj cv wceq cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI
    cW cgd-lineval cfv vw cv wceq wa wa vh cv cA cI cW cgd-lineval cfv vj cv
    cA cI cW cgd-lineval cfv wceq vh cv vj cv wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI cW
    cgd-lineval cfv vw cv wceq wa wa vh cv cA cI cW cgd-lineval cfv vw cv vj
    cv cA cI cW cgd-lineval cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI
    cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh
    cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval cfv vw
    cv wceq wa wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI cW
    cgd-lineval cfv vw cv wceq wa vh cv cA cI cW cgd-lineval cfv vw cv wceq cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv
    cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv
    wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq wa simpr vh cv cA cI cW
    cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq simpl
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa
    vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj
    cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv
    vw cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq wa wa vh cv cA cI cW
    cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq wa vj
    cv cA cI cW cgd-lineval cfv vw cv wceq cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval
    cfv vw cv wceq wa simpr vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA
    cI cW cgd-lineval cfv vw cv wceq simpr syl eqtr4d cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa vh cv cA cI cW cgd-lineval cfv vw cv wceq vj cv cA cI
    cW cgd-lineval cfv vw cv wceq wa wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa vh cv cA cI cW cgd-lineval cfv vj cv cA cI cW cgd-lineval cfv wceq vh
    cv vj cv wceq wb cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv vw cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq wa
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW csca cfv cI cfrlm co cbs
    cfv cW cbs cfv cA cI cW cgd-lineval wf1 vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa vh cv cA cI cW
    cgd-lineval cfv vj cv cA cI cW cgd-lineval cfv wceq vh cv vj cv wceq wb cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv
    cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa cA cW clindf wbr cW csca cfv cI cfrlm
    co cbs cfv cW cbs cfv cA cI cW cgd-lineval wf1 cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa cA cW clindf wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs
    cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm
    co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co
    cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr wa vw cv cW cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv
    cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr wa cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa id syl
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr cW csca cfv cI cfrlm co cbs cfv
    cW cbs cfv cA cI cW cgd-lineval wf1 wb cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca
    cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa
    vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm
    co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW
    clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr
    wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa
    vj cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv
    wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv
    cW cbs cfv wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cW clindf wbr wa id syl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cW clindf wbr simpl syl cA cI cW
    gd-independent-family-has-injective-coefficient-evaluation syl mpbid cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv
    cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv
    wcel vj cv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv
    cW csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs
    cfv wcel wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a cA cW clindf wbr wa vw cv cW cbs cfv wcel wa vh cv cW
    csca cfv cI cfrlm co cbs cfv wcel wa vj cv cW csca cfv cI cfrlm co cbs cfv
    wcel simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel
    simpr syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cW clindf
    wbr wa vw cv cW cbs cfv wcel wa vh cv cW csca cfv cI cfrlm co cbs cfv wcel
    wa vj cv cW csca cfv cI cfrlm co cbs cfv wcel simpr jca cW csca cfv cI
    cfrlm co cbs cfv cW cbs cfv vh cv vj cv cA cI cW cgd-lineval f1fveq
    syl2anc syl mpbid ex ralrimiva ralrimiva vh cv cA cI cW cgd-lineval cfv vw
    cv wceq vj cv cA cI cW cgd-lineval cfv vw cv wceq vh vj cW csca cfv cI
    cfrlm co cbs cfv vh cv vj cv wceq vh cv cA cI cW cgd-lineval cfv vj cv cA
    cI cW cgd-lineval cfv vw cv vh cv vj cv cA cI cW cgd-lineval fveq2 eqeq1d
    rmo4 sylibr ralrimiva ex cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs
    cfv wrmo vw cW cbs cfv wral cA cW clindf wbr cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca
    cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cW csca cfv cI cfrlm co cbs cfv wreu cA
    cW clindf wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA
    cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo
    vw cW cbs cfv wral wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cW
    csca cfv cI cfrlm co cbs cfv wrex vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo wa vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cW csca cfv cI cfrlm co cbs cfv wreu cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval
    cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral
    wa vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cW csca cfv cI cfrlm
    co cbs cfv wrex vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cW csca
    cfv cI cfrlm co cbs cfv wrmo cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co
    cbs cfv wrmo vw cW cbs cfv wral wa cW csca cfv cI cfrlm co c0g cfv cW csca
    cfv cI cfrlm co cbs cfv wcel cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cv cA cI cW cgd-lineval cfv cW c0g cfv
    wceq vh cW csca cfv cI cfrlm co cbs cfv wrex cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca
    cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co c0g cfv cW csca cfv
    cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a
    vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs
    cfv wrmo vw cW cbs cfv wral simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cA wf w3a cW csca cfv cI cfrlm co cgrp wcel cW csca cfv cI cfrlm co c0g
    cfv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a cW csca cfv cI cfrlm co clmod wcel cW csca cfv cI cfrlm
    co cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW csca cfv cI cfrlm
    co clmod wcel cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism
    cW csca cfv cI cfrlm co cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv
    cI cfrlm co lmodgrp syl cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI
    cfrlm co cW csca cfv cI cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv
    eqid cW csca cfv cI cfrlm co c0g cfv eqid grpidcl syl syl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq
    vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co c0g cfv
    cA cI cW cgd-lineval cfv cW c0g cfv wceq cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co
    cW cghm co wcel cW csca cfv cI cfrlm co c0g cfv cA cI cW cgd-lineval cfv
    cW c0g cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cA cI cW cgd-lineval
    cW csca cfv cI cfrlm co cW cghm co wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmghm syl cW csca cfv cI cfrlm co cW cA cI cW
    cgd-lineval cW csca cfv cI cfrlm co c0g cfv cW c0g cfv cW csca cfv cI
    cfrlm co c0g cfv eqid cW c0g cfv eqid ghmid syl syl vh cv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq vh cW csca cfv cI cfrlm co c0g cfv cW csca
    cfv cI cfrlm co cbs cfv vh cv cW csca cfv cI cfrlm co c0g cfv wceq vh cv
    cA cI cW cgd-lineval cfv cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval cfv cW c0g cfv vh cv cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval fveq2 eqeq1d rspcev syl2anc cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW c0g cfv cW cbs cfv wcel
    vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs
    cfv wrmo vw cW cbs cfv wral vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq
    vh cW csca cfv cI cfrlm co cbs cfv wrmo cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW cgrp wcel cW c0g cfv cW
    cbs cfv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI
    cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw
    cW cbs cfv wral wa cW clmod wcel cW cgrp wcel cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca
    cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf
    w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a id cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf simp1 syl syl cW lmodgrp syl cW
    cbs cfv cW cW c0g cfv cW cbs cfv eqid cW c0g cfv eqid grpidcl syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw
    cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral simpr
    vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs
    cfv wrmo vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh cW csca cfv cI
    cfrlm co cbs cfv wrmo vw cW c0g cfv cW cbs cfv vw cv cW c0g cfv wceq vh cv
    cA cI cW cgd-lineval cfv vw cv wceq vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cW csca cfv cI cfrlm co cbs cfv vw cv cW c0g cfv wceq vw cv cW
    c0g cfv vh cv cA cI cW cgd-lineval cfv vw cv cW c0g cfv wceq id eqeq2d
    rmobidv rspcv sylc jca vh cv cA cI cW cgd-lineval cfv cW c0g cfv wceq vh
    cW csca cfv cI cfrlm co cbs cfv reu5 sylibr cW clmod wcel cI cvv wcel cI
    cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca
    cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co c0g cfv cW csca cfv
    cI cfrlm co cbs cfv wcel cW csca cfv cI cfrlm co c0g cfv cA cI cW
    cgd-lineval cfv cW c0g cfv wceq w3a vh cv cA cI cW cgd-lineval cfv cW c0g
    cfv wceq vh cW csca cfv cI cfrlm co cbs cfv wreu cA cW clindf wbr wb cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval
    cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm
    co c0g cfv cW csca cfv cI cfrlm co cbs cfv wcel cW csca cfv cI cfrlm co
    c0g cfv cA cI cW cgd-lineval cfv cW c0g cfv wceq cW clmod wcel cI cvv wcel
    cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW
    csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral simpl cW clmod wcel
    cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv
    wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co c0g
    cfv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cA wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv
    cI cfrlm co cbs cfv wrmo vw cW cbs cfv wral simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co cgrp wcel cW csca cfv
    cI cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cW csca cfv cI cfrlm co clmod wcel cW
    csca cfv cI cfrlm co cgrp wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW clmhm co wcel cW
    csca cfv cI cfrlm co clmod wcel cA cI cW
    gd-linear-evaluation-map-is-a-module-homomorphism cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval lmhmlmod1 syl cW csca cfv cI cfrlm co lmodgrp syl
    cW csca cfv cI cfrlm co cbs cfv cW csca cfv cI cfrlm co cW csca cfv cI
    cfrlm co c0g cfv cW csca cfv cI cfrlm co cbs cfv eqid cW csca cfv cI cfrlm
    co c0g cfv eqid grpidcl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cA
    wf w3a vh cv cA cI cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm
    co cbs cfv wrmo vw cW cbs cfv wral wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cA wf w3a cW csca cfv cI cfrlm co c0g cfv cA cI cW cgd-lineval cfv cW
    c0g cfv wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a vh cv cA cI
    cW cgd-lineval cfv vw cv wceq vh cW csca cfv cI cfrlm co cbs cfv wrmo vw
    cW cbs cfv wral simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cA wf w3a cA
    cI cW cgd-lineval cW csca cfv cI cfrlm co cW cghm co wcel cW csca cfv cI
    cfrlm co c0g cfv cA cI cW cgd-lineval cfv cW c0g cfv wceq cW clmod wcel cI
    cvv wcel cI cW cbs cfv cA wf w3a cA cI cW cgd-lineval cW csca cfv cI cfrlm
    co cW clmhm co wcel cA cI cW cgd-lineval cW csca cfv cI cfrlm co cW cghm
    co wcel cA cI cW gd-linear-evaluation-map-is-a-module-homomorphism cW csca
    cfv cI cfrlm co cW cA cI cW cgd-lineval lmghm syl cW csca cfv cI cfrlm co
    cW cA cI cW cgd-lineval cW csca cfv cI cfrlm co c0g cfv cW c0g cfv cW csca
    cfv cI cfrlm co c0g cfv eqid cW c0g cfv eqid ghmid syl syl 3jca vh cA cW
    csca cfv cI cfrlm co c0g cfv cI cW cW c0g cfv
    gd-attainable-vector-has-unique-coefficients-iff-family-is-independent syl
    mpbid ex impbid
  $.
$}

${
  $( GOD1TEXT:231456:232050 $)
  $d x k $.
  $d x W $.
  $d k W $.
  gd-zero-module-has-empty-generating-independent-family $p |- ( ( W e. LMod
    /\ ( Base ` W ) = { ( 0g ` W ) } ) -> ( (/) LIndF W /\ ( ( LSpan ` W ) `
    ran (/) ) = ( Base ` W ) ) ) $=
    cW clmod wcel cW cbs cfv cW c0g cfv csn wceq wa c0 cW clindf wbr c0 crn cW
    clspn cfv cfv cW cbs cfv wceq cW clmod wcel cW cbs cfv cW c0g cfv csn wceq
    wa c0 cW clindf wbr vk cv vx cv c0 cfv cW cvsca cfv co c0 c0 vx cv csn
    cdif cima cW clspn cfv cfv wcel wn vk cW csca cfv cbs cfv cW csca cfv c0g
    cfv csn cdif wral vx c0 wral vk cv vx cv c0 cfv cW cvsca cfv co c0 c0 vx
    cv csn cdif cima cW clspn cfv cfv wcel wn vk cW csca cfv cbs cfv cW csca
    cfv c0g cfv csn cdif wral vx c0 wral cW clmod wcel cW cbs cfv cW c0g cfv
    csn wceq wa vk cv vx cv c0 cfv cW cvsca cfv co c0 c0 vx cv csn cdif cima
    cW clspn cfv cfv wcel wn vk cW csca cfv cbs cfv cW csca cfv c0g cfv csn
    cdif wral vx ral0 a1i cW clmod wcel cW cbs cfv cW c0g cfv csn wceq wa cW
    cvv wcel c0 cvv wcel c0 cW cbs cfv c0 wf c0 cW clindf wbr vk cv vx cv c0
    cfv cW cvsca cfv co c0 c0 vx cv csn cdif cima cW clspn cfv cfv wcel wn vk
    cW csca cfv cbs cfv cW csca cfv c0g cfv csn cdif wral vx c0 wral wb cW
    clmod wcel cW cbs cfv cW c0g cfv csn wceq wa cW clmod wcel cW cvv wcel cW
    clmod wcel cW cbs cfv cW c0g cfv csn wceq simpl cW clmod elex syl c0 cvv
    wcel cW clmod wcel cW cbs cfv cW c0g cfv csn wceq wa 0ex a1i c0 cW cbs cfv
    c0 wf cW clmod wcel cW cbs cfv cW c0g cfv csn wceq wa cW cbs cfv f0 a1i vx
    cW cbs cfv cW csca cfv cW cvsca cfv vk c0 c0 cW clspn cfv cW csca cfv cbs
    cfv cW cvv cvv cW csca cfv c0g cfv cW cbs cfv eqid cW cvsca cfv eqid cW
    clspn cfv eqid cW csca cfv eqid cW csca cfv cbs cfv eqid cW csca cfv c0g
    cfv eqid islindf2 syl3anc mpbird cW clmod wcel cW cbs cfv cW c0g cfv csn
    wceq wa c0 crn cW clspn cfv cfv cW c0g cfv csn cW cbs cfv cW clmod wcel cW
    cbs cfv cW c0g cfv csn wceq wa c0 crn cW clspn cfv cfv c0 cW clspn cfv cfv
    cW c0g cfv csn c0 crn c0 cW clspn cfv rn0 fveq2i cW clmod wcel cW cbs cfv
    cW c0g cfv csn wceq wa cW clmod wcel c0 cW clspn cfv cfv cW c0g cfv csn
    wceq cW clmod wcel cW cbs cfv cW c0g cfv csn wceq simpl cW clspn cfv cW cW
    c0g cfv cW c0g cfv eqid cW clspn cfv eqid lsp0 syl eqtrid cW clmod wcel cW
    cbs cfv cW c0g cfv csn wceq simpr eqtr4d jca
  $.
$}
${
  $( GOD1TEXT:232050:232149 $)
  gd-zero-th-coordinate-power-has-single-empty-vector $p |- ( Base ` ( (
    Scalar ` W ) freeLMod (/) ) ) = { (/) } $=
    cW csca cfv c0 cfrlm co cbs cfv c1o c0 csn cW csca cfv cbs cfv c0 cmap co
    cW csca cfv c0 cfrlm co cbs cfv c1o c0 cfn wcel cW csca cfv cbs cfv c0
    cmap co cW csca cfv c0 cfrlm co cbs cfv wceq 0fi c0 cW
    gd-finite-coefficient-module-carrier-is-the-full-finite-power ax-mp cW
    csca cfv cbs cfv cvv wcel cW csca cfv cbs cfv c0 cmap co c1o wceq cW csca
    cfv cbs fvex cW csca cfv cbs cfv cvv map0e ax-mp eqtr3i df1o2 eqtri
  $.
$}

${
  $( GOD1TEXT:232196:232690 $)
  $d i H $.
  $d i I $.
  $d i T $.
  $d i Z $.
  gd-finitely-supported-family-has-finitely-many-indices-with-nonzero-value $p
    |- ( ( H : I --> T /\ I e. _V /\ Z e. _V ) -> ( H finSupp Z <-> { i e. I |
    ( H ` i ) =/= Z } e. Fin ) ) $=
    cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr cH cZ csupp co
    cfn wcel vi cv cH cfv cZ wne vi cI crab cfn wcel cI cT cH wf cI cvv wcel
    cZ cvv wcel w3a cH cZ cfsupp wbr cH cZ csupp co cfn wcel cI cT cH wf cI
    cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr cH cZ csupp co cfn wcel cI cT cH
    wf cI cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr wa cH wfun cH cZ csupp co
    cfn wcel wa cH cZ csupp co cfn wcel cI cT cH wf cI cvv wcel cZ cvv wcel
    w3a cH cZ cfsupp wbr wa cH cZ cfsupp wbr cH wfun cH cZ csupp co cfn wcel
    wa cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr simpr cI cT cH
    wf cI cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr wa cI cT cH wf cI cvv wcel
    cZ cvv wcel w3a cH cZ cfsupp wbr cH wfun cH cZ csupp co cfn wcel wa wb cI
    cT cH wf cI cvv wcel cZ cvv wcel w3a cH cZ cfsupp wbr simpl cI cT cH wf cI
    cvv wcel cZ cvv wcel w3a cH cvv wcel cZ cvv wcel cH cZ cfsupp wbr cH wfun
    cH cZ csupp co cfn wcel wa wb cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI
    cT cvv cH cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cvv wcel
    cZ cvv wcel w3a cI cT cH wf cI cT cH wf cI cvv wcel cZ cvv wcel w3a id cI
    cT cH wf cI cvv wcel cZ cvv wcel simp1 syl cI cT cH wf cI cvv wcel cZ cvv
    wcel w3a cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cvv wcel cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a id cI cT cH wf cI cvv wcel cZ cvv wcel simp2
    syl fexd cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cvv wcel
    cZ cvv wcel w3a cZ cvv wcel cI cT cH wf cI cvv wcel cZ cvv wcel w3a id cI
    cT cH wf cI cvv wcel cZ cvv wcel simp3 syl cH cvv cvv cZ isfsupp syl2anc
    syl mpbid cH wfun cH cZ csupp co cfn wcel simpr syl ex cI cT cH wf cI cvv
    wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel cH cZ cfsupp wbr cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel wa cH cZ cfsupp wbr cH
    wfun cH cZ csupp co cfn wcel wa cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH
    cZ csupp co cfn wcel wa cH wfun cH cZ csupp co cfn wcel cI cT cH wf cI cvv
    wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel wa cI cT cH wf cI cvv wcel cZ
    cvv wcel w3a cH wfun cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH cZ csupp
    co cfn wcel simpl cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cH
    wfun cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cvv wcel cZ
    cvv wcel w3a cI cT cH wf cI cT cH wf cI cvv wcel cZ cvv wcel w3a id cI cT
    cH wf cI cvv wcel cZ cvv wcel simp1 syl cI cT cH ffun syl syl cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel simpr jca cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel wa cI cT cH wf cI cvv
    wcel cZ cvv wcel w3a cH cZ cfsupp wbr cH wfun cH cZ csupp co cfn wcel wa
    wb cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH cZ csupp co cfn wcel simpl
    cI cT cH wf cI cvv wcel cZ cvv wcel w3a cH cvv wcel cZ cvv wcel cH cZ
    cfsupp wbr cH wfun cH cZ csupp co cfn wcel wa wb cI cT cH wf cI cvv wcel
    cZ cvv wcel w3a cI cT cvv cH cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT
    cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cT cH wf cI cvv wcel cZ
    cvv wcel w3a id cI cT cH wf cI cvv wcel cZ cvv wcel simp1 syl cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cvv
    wcel cI cT cH wf cI cvv wcel cZ cvv wcel w3a id cI cT cH wf cI cvv wcel cZ
    cvv wcel simp2 syl fexd cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH
    wf cI cvv wcel cZ cvv wcel w3a cZ cvv wcel cI cT cH wf cI cvv wcel cZ cvv
    wcel w3a id cI cT cH wf cI cvv wcel cZ cvv wcel simp3 syl cH cvv cvv cZ
    isfsupp syl2anc syl mpbird ex impbid cI cT cH wf cI cvv wcel cZ cvv wcel
    w3a cH cZ csupp co vi cv cH cfv cZ wne vi cI crab cfn cI cT cH wf cI cvv
    wcel cZ cvv wcel w3a cH cI wfn cI cvv wcel cZ cvv wcel cH cZ csupp co vi
    cv cH cfv cZ wne vi cI crab wceq cI cT cH wf cI cvv wcel cZ cvv wcel w3a
    cI cT cH wf cH cI wfn cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf
    cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cT cH wf cI cvv wcel cZ cvv
    wcel w3a id cI cT cH wf cI cvv wcel cZ cvv wcel simp1 syl cI cT cH ffn syl
    cI cT cH wf cI cvv wcel cZ cvv wcel w3a cI cT cH wf cI cvv wcel cZ cvv
    wcel w3a cI cvv wcel cI cT cH wf cI cvv wcel cZ cvv wcel w3a id cI cT cH
    wf cI cvv wcel cZ cvv wcel simp2 syl cI cT cH wf cI cvv wcel cZ cvv wcel
    w3a cI cT cH wf cI cvv wcel cZ cvv wcel w3a cZ cvv wcel cI cT cH wf cI cvv
    wcel cZ cvv wcel w3a id cI cT cH wf cI cvv wcel cZ cvv wcel simp3 syl vi
    cH cvv cvv cI cZ suppvalfn syl3anc eleq1d bitrd
  $.
$}
${
  $( GOD1TEXT:232690:233007 $)
  gd-finite-support-is-a-finite-subset-of-the-family-index-set $p |- ( ( ( W
    e. LMod /\ I e. _V /\ H : I --> ( Base ` W ) ) /\ H finSupp ( 0g ` W ) )
    -> ( ( H supp ( 0g ` W ) ) e. Fin /\ ( H supp ( 0g ` W ) ) C_ I ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    wa cH cW c0g cfv csupp co cfn wcel cH cW c0g cfv csupp co cI wss cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cH cW
    c0g cfv cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr simpr fsuppimpd cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cH cW c0g cfv csupp co cH cdm wss cH cW
    c0g cfv csupp co cI wss cH cW c0g cfv csupp co cH cdm wss cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cH cW c0g cfv
    suppssdm a1i cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cH cdm cI cH cW c0g cfv csupp co cW clmod wcel cI cvv
    wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cI cW cbs cfv cH
    wf cH cdm cI wceq cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cI
    cW cbs cfv cH wf cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    simp3 syl cI cW cbs cfv cH fdm syl sseq2d mpbid jca
  $.
$}
${
  $( GOD1PRF:233007:233127 $)
  gd-sum-of-finitely-supported-family-equals-sum-on-any-finite-support-superset
    $p |- ( ( ( ( W e. LMod /\ I e. _V /\ H : I --> ( Base ` W ) ) /\ H
    finSupp ( 0g ` W ) ) /\ ( J e. Fin /\ J C_ I /\ ( H supp ( 0g ` W ) ) C_ J
    ) ) -> ( W gsum ( H |` J ) ) = ( W gsum H ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cI cW cbs
    cfv cH cW cvv cJ cW c0g cfv cW cbs cfv eqid cW c0g cfv eqid cW clmod wcel
    cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn
    wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel cW ccmn
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    wa cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss
    w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cW clmod
    wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf simp1 syl
    syl cW lmodcmn syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss
    w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp
    co cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf simp2
    syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa
    cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    wa cI cW cbs cfv cH wf cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co
    cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cI
    cW cbs cfv cH wf cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    simp3 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a
    wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a cH cW c0g cfv
    csupp co cJ wss cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss
    w3a simpr cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss simp3 syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa
    cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cH cW c0g
    cfv cfsupp wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr simpr syl gsumres
  $.
$}
${
  $( GOD1PRF:233007:233127 $)
  gd-finitely-supported-sum-is-independent-of-finite-containing-index-set $p
    |- ( ( ( ( ( W e. LMod /\ I e. _V /\ H : I --> ( Base ` W ) ) /\ H finSupp
    ( 0g ` W ) ) /\ ( J e. Fin /\ J C_ I /\ ( H supp ( 0g ` W ) ) C_ J ) ) /\
    ( T e. Fin /\ T C_ I /\ ( H supp ( 0g ` W ) ) C_ T ) ) -> ( W gsum ( H |`
    J ) ) = ( W gsum ( H |` T ) ) ) $=
    cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn wcel
    cT cI wss cH cW c0g cfv csupp co cT wss w3a wa cW cH cJ cres cgsu co cW cH
    cgsu co cW cH cT cres cgsu co cW clmod wcel cI cvv wcel cI cW cbs cfv cH
    wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv
    csupp co cJ wss w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss
    w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa
    cW cH cJ cres cgsu co cW cH cgsu co wceq cW clmod wcel cI cvv wcel cI cW
    cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW
    c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp
    co cT wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ
    wss w3a wa cI cW cbs cfv cH cW cvv cJ cW c0g cfv cW cbs cfv eqid cW c0g
    cfv eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa
    cW clmod wcel cW ccmn wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp
    co cJ wss w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs
    cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g
    cfv csupp co cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH
    wf w3a cH cW c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf w3a cW clmod wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cH cW c0g cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH
    wf simp1 syl syl cW lmodcmn syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH
    wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv
    csupp co cJ wss w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cH cW c0g cfv cfsupp wbr wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW
    c0g cfv csupp co cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf w3a cH cW c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cH wf w3a cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf simp2 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ
    wss w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cI cW cbs cfv cH wf cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv
    csupp co cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH
    wf w3a cI cW cbs cfv cH wf cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf simp3 syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ
    wss w3a wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a cH cW
    c0g cfv csupp co cJ wss cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co
    cJ wss w3a simpr cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss simp3
    syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp
    wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cH cW
    c0g cfv cfsupp wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss
    w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr simpr syl gsumres syl cW clmod wcel cI cvv wcel cI cW cbs cfv
    cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv
    csupp co cJ wss w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss
    w3a wa cI cW cbs cfv cH cW cvv cT cW c0g cfv cW cbs cfv eqid cW c0g cfv
    eqid cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa
    cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a wa cW clmod wcel
    cW ccmn wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a
    wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ
    cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa
    cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT
    cI wss cH cW c0g cfv csupp co cT wss w3a simpl cW clmod wcel cI cvv wcel
    cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss
    cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel cI cvv wcel cI cW cbs
    cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cW clmod wcel cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel
    cJ cI wss cH cW c0g cfv csupp co cJ wss w3a simpl cW clmod wcel cI cvv
    wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf w3a cW clmod wcel cW clmod wcel cI cvv wcel
    cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf simp1 syl syl syl cW lmodcmn syl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ
    cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT cI
    wss cH cW c0g cfv csupp co cT wss w3a wa cW clmod wcel cI cvv wcel cI cW
    cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW
    c0g cfv csupp co cJ wss w3a wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW
    cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW
    c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp
    co cT wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ
    wss w3a wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr wa cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp
    co cJ wss w3a simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH
    cW c0g cfv cfsupp wbr wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a
    cI cvv wcel cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf simp2
    syl syl syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a
    wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a wa cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ
    cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cI cW cbs cfv cH
    wf cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp
    wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn
    wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a simpl cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel
    cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel cI cvv wcel
    cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cI cW cbs cfv cH wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa
    cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a simpl cW clmod
    wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cI cW cbs cfv cH wf cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf simp3 syl syl syl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa
    cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT
    cI wss cH cW c0g cfv csupp co cT wss w3a wa cT cfn wcel cT cI wss cH cW
    c0g cfv csupp co cT wss w3a cH cW c0g cfv csupp co cT wss cW clmod wcel cI
    cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel
    cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cT cfn wcel cT cI wss cH cW
    c0g cfv csupp co cT wss w3a simpr cT cfn wcel cT cI wss cH cW c0g cfv
    csupp co cT wss simp3 syl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf
    w3a cH cW c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp
    co cJ wss w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a
    wa cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp
    wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cH cW
    c0g cfv cfsupp wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW
    c0g cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss
    w3a wa cT cfn wcel cT cI wss cH cW c0g cfv csupp co cT wss w3a simpl cW
    clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa
    cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a wa cW clmod wcel
    cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv cfsupp wbr wa cH cW c0g
    cfv cfsupp wbr cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g
    cfv cfsupp wbr wa cJ cfn wcel cJ cI wss cH cW c0g cfv csupp co cJ wss w3a
    simpl cW clmod wcel cI cvv wcel cI cW cbs cfv cH wf w3a cH cW c0g cfv
    cfsupp wbr simpr syl syl gsumres eqtr4d
  $.
$}

${
  $( GOD1TEXT:229826:230483 $)
  gd-abelian-group-basis-iff-integer-coefficient-evaluation-is-bijective $p |-
    ( ( G e. Abel /\ I e. Fin /\ A : I --> ( Base ` G ) ) -> ( ( A LIndF (
    ZMod ` G ) /\ ( ( LSpan ` ( ZMod ` G ) ) ` ran A ) = ( Base ` G ) ) <->
    GodLinearEval ( ( ZMod ` G ) , I , A ) : ( ZZ ^m I ) -1-1-onto-> ( Base `
    G ) ) ) $=
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cA cG czlm cfv clindf wbr
    cA crn cG czlm cfv clspn cfv cfv cG czlm cfv cbs cfv wceq wa cG czlm cfv
    csca cfv cI cfrlm co cbs cfv cG czlm cfv cbs cfv cA cI cG czlm cfv
    cgd-lineval wf1o cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa cz cI cmap co cG cbs cfv cA cI cG czlm cfv
    cgd-lineval wf1o cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG czlm
    cfv clmod wcel cI cvv wcel cI cG czlm cfv cbs cfv cA wf w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG czlm cfv cbs cfv wceq wa cG
    czlm cfv csca cfv cI cfrlm co cbs cfv cG czlm cfv cbs cfv cA cI cG czlm
    cfv cgd-lineval wf1o wb cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG czlm cfv clmod wcel cI cvv wcel cI cG czlm cfv cbs cfv cA wf cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cG czlm cfv clmod
    wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp1
    syl cG cabl wcel cG czlm cfv clmod wcel cG cG czlm cfv cG czlm cfv eqid
    zlmlmod biimpi syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cfn
    wcel cI cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cfn wcel cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf simp2 syl cI cfn elex syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cI cG cbs cfv cA wf cI cG czlm cfv cbs cfv cA wf cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cI cG cbs cfv cA wf cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    id cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp3 syl cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cG czlm cfv cbs cfv cA cI cG
    cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs cfv eqid zlmbas
    a1i feq3d mpbid 3jca cA cI cG czlm cfv
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq cA crn cG czlm cfv clspn cfv cfv cG czlm cfv
    cbs cfv wceq cA cG czlm cfv clindf wbr cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cG czlm cfv cbs cfv cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs cfv eqid
    zlmbas a1i eqeq2d anbi2d cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG czlm cfv csca cfv cI cfrlm co cbs cfv cG czlm cfv cbs cfv cA cI cG czlm
    cfv cgd-lineval wf1o cz cI cmap co cG cbs cfv cA cI cG czlm cfv
    cgd-lineval wf1o cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG czlm
    cfv csca cfv cI cfrlm co cbs cfv cz cI cmap co cG czlm cfv cbs cfv cG cbs
    cfv cA cI cG czlm cfv cgd-lineval cA cI cG czlm cfv cgd-lineval cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cA cI cG czlm cfv cgd-lineval
    eqidd cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cz cI cmap co cG
    czlm cfv csca cfv cI cfrlm co cbs cfv cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cz cI cmap co cG czlm cfv csca cfv cbs cfv cI cmap co cG
    czlm cfv csca cfv cI cfrlm co cbs cfv cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cz cG czlm cfv csca cfv cbs cfv cI cmap cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cz czring cbs cfv cG czlm cfv csca cfv cbs
    cfv zringbas cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a czring cG
    czlm cfv csca cfv cbs cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cvv wcel czring cG czlm cfv csca cfv wceq cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cabl wcel cG cvv wcel cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf simp1 syl cG cabl elex syl cG cvv cG czlm cfv
    cG czlm cfv eqid zlmsca syl fveq2d eqtrid oveq1d cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf w3a cI cfn wcel cG czlm cfv csca cfv cbs cfv cI cmap
    co cG czlm cfv csca cfv cI cfrlm co cbs cfv wceq cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cI cfn wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf simp2 syl cI cG czlm cfv
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqtrd
    eqcomd cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cG czlm
    cfv cbs cfv cG cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf w3a cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs
    cfv eqid zlmbas a1i eqcomd f1oeq123d bicomd 3bitr4d
  $.
$}
${
  $( GOD1TEXT:229826:230483 $)
  $d f g x $.
  $d f G $.
  $d f I $.
  $d f A $.
  $d f U $.
  $d g G $.
  $d g I $.
  $d g A $.
  $d g U $.
  $d x G $.
  $d x I $.
  $d x A $.
  $d x U $.
  gd-abelian-group-basis-uses-integer-multiples-and-original-group-sum $p |- (
    ( ( G e. Abel /\ I e. Fin /\ A : I --> ( Base ` G ) ) /\ U e. ( ZZ ^m I )
    ) -> ( GodLinearEval ( ( ZMod ` G ) , I , A ) ` U ) = ( G gsum ( U oF ( .g
    ` G ) A ) ) ) $=
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel wa
    cU cA cI cG czlm cfv cgd-lineval cfv cG czlm cfv cU cA cG czlm cfv cvsca
    cfv cof co cgsu co cG czlm cfv cU cA cG cmg cfv cof co cgsu co cG cU cA cG
    cmg cfv cof co cgsu co cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU
    cz cI cmap co wcel wa cU cG czlm cfv csca cfv cI cfrlm co cbs cfv wcel cU
    cA cI cG czlm cfv cgd-lineval cfv cG czlm cfv cU cA cG czlm cfv cvsca cfv
    cof co cgsu co wceq cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz
    cI cmap co wcel wa cU cz cI cmap co cG czlm cfv csca cfv cI cfrlm co cbs
    cfv cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel
    simpr cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co
    wcel wa cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cz cI cmap co cG
    czlm cfv csca cfv cI cfrlm co cbs cfv wceq cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cU cz cI cmap co wcel simpl cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cz cI cmap co cG czlm cfv csca cfv cbs cfv cI cmap co
    cG czlm cfv csca cfv cI cfrlm co cbs cfv cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cz cG czlm cfv csca cfv cbs cfv cI cmap cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cz czring cbs cfv cG czlm cfv csca cfv
    cbs cfv zringbas cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a czring
    cG czlm cfv csca cfv cbs cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG cvv wcel czring cG czlm cfv csca cfv wceq cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cG cabl wcel cG cvv wcel cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cabl wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf simp1 syl cG cabl elex syl cG cvv cG czlm
    cfv cG czlm cfv eqid zlmsca syl fveq2d eqtrid oveq1d cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cI cfn wcel cG czlm cfv csca cfv cbs cfv cI
    cmap co cG czlm cfv csca cfv cI cfrlm co cbs cfv wceq cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cI cfn wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp2 syl cI cG czlm cfv
    gd-finite-coefficient-module-carrier-is-the-full-finite-power syl eqtrd
    syl eleqtrd cA cU cI cG czlm cfv
    gd-linear-evaluation-value-is-sum-of-scalar-multiples syl cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel wa cU cA cG czlm
    cfv cvsca cfv cof co cU cA cG cmg cfv cof co cG czlm cfv cgsu cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel wa cG czlm cfv
    cvsca cfv cof cG cmg cfv cof cU cA cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cU cz cI cmap co wcel wa cG czlm cfv cvsca cfv cG cmg cfv cG
    czlm cfv cvsca cfv cG cmg cfv wceq cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cU cz cI cmap co wcel wa cG cmg cfv cG czlm cfv cvsca cfv cG cmg
    cfv cG cG czlm cfv cG czlm cfv eqid cG cmg cfv eqid zlmvsca eqcomi a1i
    ofeqd oveqd oveq2d cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz
    cI cmap co wcel wa cU cA cG cmg cfv cof co cG czlm cfv cG cvv cvv cvv cU
    cA cG cmg cfv cof co cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cU cz cI cmap co wcel wa cU cA cG cmg cfv cof ovex a1i cG czlm cfv cvv
    wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co
    wcel wa cG czlm fvex a1i cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cU cz cI cmap co wcel wa cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap
    co wcel simpl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cG cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf simp1 syl cG cabl elex syl syl cG czlm cfv cbs cfv cG cbs cfv wceq cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel wa cG
    cbs cfv cG czlm cfv cbs cfv cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG
    cbs cfv eqid zlmbas eqcomi a1i cG czlm cfv cplusg cfv cG cplusg cfv wceq
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cU cz cI cmap co wcel wa
    cG cplusg cfv cG czlm cfv cplusg cfv cG cplusg cfv cG cG czlm cfv cG czlm
    cfv eqid cG cplusg cfv eqid zlmplusg eqcomi a1i gsumpropd 3eqtrd
  $.
$}

${
  $( GOD1TEXT:230483:230874 $)
  gd-full-integer-coordinate-power-is-infinite-at-nonempty-index-set $p |- ( (
    I e. _V /\ I =/= (/) ) -> -. ( ZZ ^m I ) e. Fin ) $=
    cI cvv wcel cI c0 wne wa cz cI cmap co cfn wcel cz cfn wcel cz cfn wcel wn
    cI cvv wcel cI c0 wne wa cz cfn wcel cn cfn wcel nnnfi cz cfn wcel cn cz
    wss cn cfn wcel nnssz cz cn ssfi mpan2 mto a1i cI cvv wcel cI c0 wne wa cz
    cI cmap co cfn wcel wa cz cI cmap co cfn wcel cz cz cI cmap co cdom wbr cz
    cfn wcel cI cvv wcel cI c0 wne wa cz cI cmap co cfn wcel simpr cI cvv wcel
    cI c0 wne wa cz cI cmap co cfn wcel wa cI cvv wcel cI c0 wne wa cz cz cI
    cmap co cdom wbr cI cvv wcel cI c0 wne wa cz cI cmap co cfn wcel simpl cI
    cvv wcel cI c0 wne wa cz cvv wcel cI cvv wcel cI c0 wne cz cz cI cmap co
    cdom wbr cz cvv wcel cI cvv wcel cI c0 wne wa zex a1i cI cvv wcel cI c0
    wne simpl cI cvv wcel cI c0 wne simpr cz cI cvv cvv mapdom3 syl3anc syl cz
    cI cmap co cz domfi syl2anc mtand
  $.
$}
${
  $( GOD1TEXT:230483:230874 $)
  $d b W $.
  gd-module-with-finite-carrier-is-finitely-generated $p |- ( ( W e. LMod /\ (
    Base ` W ) e. Fin ) -> W e. LFinGen ) $=
    cW clmod wcel cW cbs cfv cfn wcel wa cW clfig wcel vb cv cfn wcel vb cv cW
    clspn cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex cW clmod wcel cW
    cbs cfv cfn wcel wa cW cbs cfv cW cbs cfv cpw wcel cW cbs cfv cfn wcel cW
    cbs cfv cW clspn cfv cfv cW cbs cfv wceq wa vb cv cfn wcel vb cv cW clspn
    cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex cW cbs cfv cW cbs cfv
    cpw wcel cW clmod wcel cW cbs cfv cfn wcel wa cW cbs cfv cW cbs cfv cpw
    wcel cW cbs cfv cW cbs cfv wss cW cbs cfv ssid cW cbs cfv cW cbs cfv cW
    cbs fvex elpw2 mpbir a1i cW clmod wcel cW cbs cfv cfn wcel wa cW cbs cfv
    cfn wcel cW cbs cfv cW clspn cfv cfv cW cbs cfv wceq cW clmod wcel cW cbs
    cfv cfn wcel simpr cW clmod wcel cW cbs cfv cfn wcel wa cW clmod wcel cW
    cbs cfv cW clss cfv wcel cW cbs cfv cW clspn cfv cfv cW cbs cfv wceq cW
    clmod wcel cW cbs cfv cfn wcel simpl cW clmod wcel cW cbs cfv cfn wcel wa
    cW clmod wcel cW cbs cfv cW clss cfv wcel cW clmod wcel cW cbs cfv cfn
    wcel simpl cW clss cfv cW cbs cfv cW cW cbs cfv eqid cW clss cfv eqid lss1
    syl cW clss cfv cW cbs cfv cW clspn cfv cW cW clss cfv eqid cW clspn cfv
    eqid lspid syl2anc jca vb cv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv
    wceq wa cW cbs cfv cfn wcel cW cbs cfv cW clspn cfv cfv cW cbs cfv wceq wa
    vb cW cbs cfv cW cbs cfv cpw vb cv cW cbs cfv wceq vb cv cfn wcel cW cbs
    cfv cfn wcel vb cv cW clspn cfv cfv cW cbs cfv wceq cW cbs cfv cW clspn
    cfv cfv cW cbs cfv wceq vb cv cW cbs cfv cfn eleq1 vb cv cW cbs cfv wceq
    vb cv cW clspn cfv cfv cW cbs cfv cW clspn cfv cfv cW cbs cfv vb cv cW cbs
    cfv cW clspn cfv fveq2 eqeq1d anbi12d rspcev syl2anc cW clmod wcel cW cbs
    cfv cfn wcel wa cW clmod wcel cW clfig wcel vb cv cfn wcel vb cv cW clspn
    cfv cfv cW cbs cfv wceq wa vb cW cbs cfv cpw wrex wb cW clmod wcel cW cbs
    cfv cfn wcel simpl cW vb
    gd-module-is-finitely-generated-iff-carrier-is-span-of-finite-subset syl
    mpbird
  $.
$}
${
  $( GOD1TEXT:230483:230874 $)
  gd-finite-abelian-group-is-finitely-generated-over-integers $p |- ( ( G e.
    Abel /\ ( Base ` G ) e. Fin ) -> ( ZMod ` G ) e. LFinGen ) $=
    cG cabl wcel cG cbs cfv cfn wcel wa cG czlm cfv clmod wcel cG czlm cfv cbs
    cfv cfn wcel cG czlm cfv clfig wcel cG cabl wcel cG cbs cfv cfn wcel wa cG
    cabl wcel cG czlm cfv clmod wcel cG cabl wcel cG cbs cfv cfn wcel simpl cG
    cabl wcel cG czlm cfv clmod wcel cG cG czlm cfv cG czlm cfv eqid zlmlmod
    biimpi syl cG cabl wcel cG cbs cfv cfn wcel wa cG cbs cfv cfn wcel cG czlm
    cfv cbs cfv cfn wcel cG cabl wcel cG cbs cfv cfn wcel simpr cG cbs cfv cG
    czlm cfv cbs cfv cfn cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs cfv
    eqid zlmbas eleq1i sylib cG czlm cfv
    gd-module-with-finite-carrier-is-finitely-generated syl2anc
  $.
$}
${
  $( GOD1TEXT:230483:230874 $)
  gd-finite-nonzero-abelian-group-has-no-finite-integer-basis $p |- ( ( ( G e.
    Abel /\ I e. Fin /\ A : I --> ( Base ` G ) ) /\ ( Base ` G ) e. Fin /\ (
    Base ` G ) =/= { ( 0g ` G ) } ) -> -. ( A LIndF ( ZMod ` G ) /\ ( ( LSpan
    ` ( ZMod ` G ) ) ` ran A ) = ( Base ` G ) ) ) $=
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa cG cbs cfv cG c0g cfv csn wceq cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq wa wa cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv cG c0g cfv csn cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa cA crn cG
    czlm cfv clspn cfv cfv cG cbs cfv wceq cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa
    simpr cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs
    cfv wceq simpr syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs
    cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr
    cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cA crn cG czlm cfv
    clspn cfv cfv c0 cG czlm cfv clspn cfv cfv cG c0g cfv csn cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv wceq wa wa cA crn c0 cG czlm cfv clspn cfv cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn
    wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs
    cfv wceq wa wa cA crn c0 crn c0 cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cA
    c0 cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cA c0 wfn cA c0 wceq cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa wa cA cI wfn cA c0 wfn cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA
    cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa
    wa cI cG cbs cfv cA wf cA cI wfn cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cG cbs cfv cA wf cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne simp1 syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cI cG cbs cfv cA
    wf cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf simp3 syl syl cI cG cbs cfv cA ffn syl cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cI c0 cA cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cI
    c0 wceq cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn
    wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG
    czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cI c0 wne wn cI c0 wceq wn wn
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cI c0 wne cz cI cmap co cfn wcel
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cz cI cmap co cfn wcel cG cbs cfv
    cfn wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn
    wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG
    czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a
    cG cbs cfv cfn wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne simp2 syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cz cI cmap co
    cG cbs cfv cen wbr cz cI cmap co cfn wcel cG cbs cfv cfn wcel wb cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cz cI cmap co cvv wcel cz cI cmap co cG cbs cfv
    cA cI cG czlm cfv cgd-lineval wf1o cz cI cmap co cG cbs cfv cen wbr cz cI
    cmap co cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs
    cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr
    cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cz cI cmap ovex a1i
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cA cG czlm cfv clindf wbr cA crn
    cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa cz cI cmap co cG cbs cfv cA
    cI cG czlm cfv cgd-lineval wf1o cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpr
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa cz cI cmap co cG cbs cfv cA cI cG czlm cfv cgd-lineval
    wf1o wb cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn
    wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG
    czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne
    w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv
    wceq wa simpl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne simp1 syl cA cG cI
    gd-abelian-group-basis-iff-integer-coefficient-evaluation-is-bijective syl
    mpbid cz cI cmap co cG cbs cfv cvv cA cI cG czlm cfv cgd-lineval f1oeng
    syl2anc cz cI cmap co cG cbs cfv enfi syl mpbird cG cabl wcel cI cfn wcel
    cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne
    w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv
    wceq wa wa cI c0 wne cz cI cmap co cfn wcel wn cG cabl wcel cI cfn wcel cI
    cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a
    cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq
    wa wa cI c0 wne wa cI cvv wcel cI c0 wne cz cI cmap co cfn wcel wn cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cI c0 wne wa cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa
    cI cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA
    crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cI c0 wne simpl cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cI cvv wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa simpl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp1 syl cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cI cfn wcel cI cvv wcel cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv
    cA wf w3a cI cfn wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf simp2 syl cI cfn elex syl syl
    syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel
    cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cI c0 wne simpr cI cvv wcel cI c0
    wne wa cz cI cmap co cfn wcel cz cfn wcel cz cfn wcel wn cI cvv wcel cI c0
    wne wa cz cfn wcel cn cfn wcel nnnfi cz cfn wcel cn cz wss cn cfn wcel
    nnssz cz cn ssfi mpan2 mto a1i cI cvv wcel cI c0 wne wa cz cI cmap co cfn
    wcel wa cz cI cmap co cfn wcel cz cz cI cmap co cdom wbr cz cfn wcel cI
    cvv wcel cI c0 wne wa cz cI cmap co cfn wcel simpr cI cvv wcel cI c0 wne
    wa cz cI cmap co cfn wcel wa cI cvv wcel cI c0 wne wa cz cz cI cmap co
    cdom wbr cI cvv wcel cI c0 wne wa cz cI cmap co cfn wcel simpl cI cvv wcel
    cI c0 wne wa cz cvv wcel cI cvv wcel cI c0 wne cz cz cI cmap co cdom wbr
    cz cvv wcel cI cvv wcel cI c0 wne wa zex a1i cI cvv wcel cI c0 wne simpl
    cI cvv wcel cI c0 wne simpr cz cI cvv cvv mapdom3 syl3anc syl cz cI cmap
    co cz domfi syl2anc mtand syl2anc ex mt2d cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA
    cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa
    wa cI c0 wne cI c0 wceq wn cI c0 wne cI c0 wceq wn wb cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn
    wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs
    cfv wceq wa wa cI c0 df-ne a1i notbid mpbid notnotrd fneq2d mpbid cA fn0
    sylib rneqd rn0 eqtrdi fveq2d cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa c0 cG
    czlm cfv clspn cfv cfv cG czlm cfv c0g cfv csn cG c0g cfv csn cG cabl wcel
    cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa wa cG czlm cfv clmod wcel c0 cG czlm cfv clspn cfv cfv
    cG czlm cfv c0g cfv csn wceq cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG czlm cfv clmod wcel cG cabl
    wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cabl wcel cI cfn
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne simp1 syl cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cabl wcel cG czlm cfv clmod wcel cG cabl wcel cI cfn wcel cI cG
    cbs cfv cA wf w3a cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a id cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf simp1 syl cG cabl wcel cG czlm cfv clmod wcel
    cG cG czlm cfv cG czlm cfv eqid zlmlmod biimpi syl syl cG czlm cfv clspn
    cfv cG czlm cfv cG czlm cfv c0g cfv cG czlm cfv c0g cfv eqid cG czlm cfv
    clspn cfv eqid lsp0 syl cG c0g cfv cG czlm cfv c0g cfv cG cG czlm cfv cG
    c0g cfv cG czlm cfv eqid cG c0g cfv eqid zlm0 sneqi eqtr4di eqtrd eqtr3d
    cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cbs cfv cG c0g cfv csn wne cG
    cbs cfv cG c0g cfv csn wceq wn cG cabl wcel cI cfn wcel cI cG cbs cfv cA
    wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG
    cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cG cbs cfv cG c0g cfv csn wne cG cabl wcel cI
    cfn wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv wceq wa simpl cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp3 syl cG cbs cfv cG c0g
    cfv csn df-ne sylib pm2.65da
  $.
$}
${
  $( GOD1TEXT:230483:230874 $)
  gd-finite-nonzero-abelian-group-has-no-integer-basis-with-any-index-set $p
    |- ( ( ( G e. Abel /\ I e. _V /\ A : I --> ( Base ` G ) ) /\ ( Base ` G )
    e. Fin /\ ( Base ` G ) =/= { ( 0g ` G ) } ) -> -. ( A LIndF ( ZMod ` G )
    /\ ( ( LSpan ` ( ZMod ` G ) ) ` ran A ) = ( Base ` G ) ) ) $=
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa cA
    cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa
    wn cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wn
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cG cabl wcel cI cfn wcel cI cG cbs cfv cA wf cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv
    cA wf w3a cG cabl wcel cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI
    cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cabl wcel
    cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa simpl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp1 syl cG cabl wcel
    cI cvv wcel cI cG cbs cfv cA wf simp1 syl cG cabl wcel cI cvv wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA
    cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa
    wa cG czlm cfv cbs cfv cfn wcel cI cG czlm cfv cbs cfv cdom wbr cI cfn
    wcel cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel
    cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cbs cfv cG czlm cfv cbs cfv cfn
    cG cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cvv wcel cI cG cbs cfv
    cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG
    cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs cfv eqid zlmbas a1i cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cbs cfv cfn wcel
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel cI cvv wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp2
    syl eqeltrrd cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA
    crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG czlm cfv cbs cfv
    cvv wcel cI cG czlm cfv cbs cfv cA wf1 cI cG czlm cfv cbs cfv cdom wbr cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq wa wa cG czlm cfv cbs fvexd cG cabl wcel cI
    cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv wceq wa wa cG czlm cfv clmod wcel cI cvv wcel cI cG czlm cfv cbs
    cfv cA wf w3a cG czlm cfv csca cfv cnzr wcel cA cG czlm cfv clindf wbr cI
    cG czlm cfv cbs cfv cA wf1 cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG czlm
    cfv clmod wcel cI cvv wcel cI cG czlm cfv cbs cfv cA wf cG cabl wcel cI
    cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv wceq wa wa cG cabl wcel cG czlm cfv clmod wcel cG cabl wcel cI cvv
    wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn
    wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs
    cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cabl
    wcel cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel
    cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cvv wcel cI
    cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a
    cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq
    wa simpl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn
    wcel cG cbs cfv cG c0g cfv csn wne simp1 syl cG cabl wcel cI cvv wcel cI
    cG cbs cfv cA wf simp1 syl cG cabl wcel cG czlm cfv clmod wcel cG cG czlm
    cfv cG czlm cfv eqid zlmlmod biimpi syl cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cI cvv wcel cG cabl wcel
    cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cabl wcel cI cvv
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne simp1 syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA
    wf simp2 syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA
    crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cI cG cbs cfv cA wf cI
    cG czlm cfv cbs cfv cA wf cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cI cG cbs cfv cA wf cG cabl wcel
    cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv
    cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cabl wcel cI cvv
    wcel cI cG cbs cfv cA wf w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne simp1 syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA
    wf simp3 syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA
    crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cbs cfv cG czlm cfv
    cbs cfv cA cI cG cbs cfv cG czlm cfv cbs cfv wceq cG cabl wcel cI cvv wcel
    cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne
    w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv
    wceq wa wa cG cbs cfv cG cG czlm cfv cG czlm cfv eqid cG cbs cfv eqid
    zlmbas a1i feq3d mpbid 3jca cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf
    w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa czring
    cG czlm cfv csca cfv cnzr cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cvv
    wcel czring cG czlm cfv csca cfv wceq cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG
    czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa
    cG cabl wcel cG cvv wcel cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv
    clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cabl wcel cG cabl wcel cI cvv
    wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn
    wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs
    cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv
    cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cabl wcel cI cvv wcel cI cG
    cbs cfv cA wf w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs
    cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr
    cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel cI
    cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne simp1 syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf simp1 syl
    cG cabl elex syl cG cvv cG czlm cfv cG czlm cfv eqid zlmsca syl czring
    cnzr wcel cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn
    wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG
    czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa zringnzr a1i eqeltrrd cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cA cG czlm cfv clindf wbr cA crn cG czlm cfv
    clspn cfv cfv cG cbs cfv wceq wa cA cG czlm cfv clindf wbr cG cabl wcel cI
    cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv
    csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG
    cbs cfv wceq wa simpr cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn
    cfv cfv cG cbs cfv wceq simpl syl cA cI cG czlm cfv
    gd-independent-family-over-nonzero-ring-has-distinct-vectors syl3anc cI cG
    czlm cfv cbs cfv cvv cA f1domg sylc cG czlm cfv cbs cfv cI domfi syl2anc
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cI cG cbs cfv cA wf cG cabl wcel cI cvv wcel cI cG cbs cfv
    cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm
    cfv clindf wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa wa cG
    cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs
    cfv cG c0g cfv csn wne w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf
    w3a cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel
    cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel cI cvv wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp1
    syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf simp3 syl 3jca cG cabl
    wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG
    c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm cfv clspn cfv
    cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a
    cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cbs cfv cfn wcel
    cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG
    cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel cI cvv wcel cI cG
    cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne simp2
    syl cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel
    cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf wbr cA crn cG czlm
    cfv clspn cfv cfv cG cbs cfv wceq wa wa cG cabl wcel cI cvv wcel cI cG cbs
    cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cG cbs
    cfv cG c0g cfv csn wne cG cabl wcel cI cvv wcel cI cG cbs cfv cA wf w3a cG
    cbs cfv cfn wcel cG cbs cfv cG c0g cfv csn wne w3a cA cG czlm cfv clindf
    wbr cA crn cG czlm cfv clspn cfv cfv cG cbs cfv wceq wa simpl cG cabl wcel
    cI cvv wcel cI cG cbs cfv cA wf w3a cG cbs cfv cfn wcel cG cbs cfv cG c0g
    cfv csn wne simp3 syl 3jca cA cG cI
    gd-finite-nonzero-abelian-group-has-no-finite-integer-basis syl ex pm2.01d
  $.
$}

${
  $( GOD1TEXT:234959:235012 $)
  $d k W $.
  gd-module-has-basis-iff-it-is-isomorphic-to-coefficient-module $p |- ( W e.
    LMod -> ( ( LBasis ` W ) =/= (/) <-> E. k W ~=m ( ( Scalar ` W ) freeLMod
    k ) ) ) $=
    vk cW csca cfv cW clbs cfv cW cW clbs cfv eqid cW csca cfv eqid lmisfree
  $.
$}
${
  $( GOD1TEXT:235012:235211 $)
  gd-left-vector-space-over-division-ring-has-a-basis $p |- ( W e. LVec -> (
    LBasis ` W ) =/= (/) ) $=
    cW clbs cfv cW cW clbs cfv eqid lbsex
  $.
$}

${
  $( GOD1TEXT:228763:229244 $)
  $d i g $.
  $d i R $.
  $d i I $.
  $d g R $.
  $d g I $.
  gd-standard-coordinate-evaluation-is-the-identity-on-the-coordinate-carrier
    $p |- ( ( R e. Ring /\ I e. _V ) -> GodLinearEval ( ( R freeLMod I ) , I ,
    ( R unitVec I ) ) = ( _I |` ( Base ` ( R freeLMod I ) ) ) ) $=
    cR crg wcel cI cvv wcel wa vg cv cR cI cfrlm co csca cfv cI cuvc co ccom
    cR cI cuvc co wceq cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm
    co csca cfv cI cuvc co ccom cR cI cuvc co wceq cid cR cI cfrlm co cbs cfv
    cres cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq vg cR cI
    cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cid cR cI cfrlm co cbs cfv cres vg cv cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI cfrlm co csca cfv cI
    cuvc co ccom cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co
    csca cfv cI cuvc co ccom cR cI cuvc co vg cv cR cI cuvc co cI cR cI cfrlm
    co cgd-lineval wceq vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co vg cv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval wceq id coeq1d eqeq1d vg cv cid cR cI cfrlm co cbs cfv cres
    wceq vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cid cR cI cfrlm co cbs
    cfv cres cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co vg cv cid
    cR cI cfrlm co cbs cfv cres wceq vg cv cid cR cI cfrlm co cbs cfv cres cR
    cI cfrlm co csca cfv cI cuvc co vg cv cid cR cI cfrlm co cbs cfv cres wceq
    id coeq1d eqeq1d cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI
    cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a vg cv cR cI cfrlm
    co csca cfv cI cuvc co ccom cR cI cuvc co wceq vg cR cI cfrlm co csca cfv
    cI cfrlm co cR cI cfrlm co clmhm co wreu cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf
    cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv
    wcel simpr cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    3jca cR cI cuvc co cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cR cI
    cfrlm co cR cI cfrlm co csca cfv cI cuvc co vg cR cI cfrlm co csca cfv cI
    cfrlm co cI cvv cR cI cfrlm co csca cfv eqid cR cI cfrlm co csca cfv cI
    cfrlm co eqid cR cI cfrlm co csca cfv cI cuvc co eqid cR cI cfrlm co cbs
    cfv eqid frlmup4 syl cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel
    cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cfrlm co cR cI
    cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm
    co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI
    cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid
    cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co
    cI cR cI cfrlm co gd-linear-evaluation-map-is-a-module-homomorphism syl cR
    crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR
    cI cfrlm co clmhm co wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co
    csca cfv cI cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel
    wa cR cI cfrlm co clmod wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm
    co cR cI cfrlm co clmhm co wcel cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR cI cfrlm co cbs cfv cR cI cfrlm co cR cI cfrlm co cbs cfv
    eqid idlmhm syl cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co
    clmhm co cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cid
    cR cI cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cR cI cfrlm co cR
    cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d oveq1d eleq2d mpbid cR crg wcel cI cvv wcel
    wa vi cI cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm
    co csca cfv cI cuvc co ccom wf cR cI cuvc co cI cR cI cfrlm co cgd-lineval
    cR cI cfrlm co csca cfv cI cuvc co ccom cI wfn cR crg wcel cI cvv wcel wa
    cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI
    cuvc co cI cR cI cfrlm co cgd-lineval wf cI cR cI cfrlm co csca cfv cI
    cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cI cR cI cfrlm co
    cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf cR crg wcel cI cvv wcel wa cR cI cfrlm co
    clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI
    cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr
    cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc
    co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI
    cuvc co cI cR cI cfrlm co
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs
    cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d mpbid cR crg wcel
    cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg wcel cI cvv wcel wa
    cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid cI cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co fco syl2anc cI cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom ffn syl cR crg wcel cI cvv wcel wa cI cR
    cI cfrlm co cbs cfv cR cI cuvc co wf cR cI cuvc co cI wfn cR cI cfrlm co
    cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cI cR cI cfrlm co cbs cfv
    cR cI cuvc co ffn syl cR crg wcel cI cvv wcel wa vi cv cI wcel wa vi cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom cfv vi cv cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cfv vi cv cR cI cuvc co cfv cR crg wcel cI cvv
    wcel wa vi cv cI wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf vi cv cI wcel vi cv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cfv vi cv
    cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa vi cv cI wcel
    simpl cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR
    cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv
    eqid uvcff cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg
    wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv
    wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg
    wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl
    cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv
    cR cI cfrlm co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI
    eqidd cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d
    mpbid cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs
    cR crg wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel
    cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR
    crg wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel
    simpl cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI
    cvv cvv cR cI cfrlm co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid syl
    cR crg wcel cI cvv wcel wa vi cv cI wcel simpr cI cR cI cfrlm co csca cfv
    cI cfrlm co cbs cfv vi cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co fvco3 syl2anc cR crg wcel cI cvv wcel wa
    vi cv cI wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co
    cbs cfv cR cI cuvc co wf w3a vi cv cI wcel vi cv cR cI cfrlm co csca cfv
    cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv vi cv cR cI
    cuvc co cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg wcel
    cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf w3a cR crg wcel cI cvv wcel wa vi cv cI wcel simpl cR
    crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR
    cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR
    cI cfrlm co cbs cfv eqid uvcff 3jca syl cR crg wcel cI cvv wcel wa vi cv
    cI wcel simpr cR cI cuvc co cI vi cv cR cI cfrlm co
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    eqtrd eqfnfvd cR crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co
    cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cid cR cI cfrlm co cbs cfv cres cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co wceq
    cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cI
    cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cR cI cfrlm
    co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cR crg wcel cI cvv wcel wa
    cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cR cI
    cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR cR cI cfrlm co
    csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR
    cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg wcel cR cvv
    wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel cI cvv wcel
    simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca syl2anc
    oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg wcel cI cvv wcel wa cR
    cI cfrlm co cbs cfv eqidd feq123d mpbid cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co fcoi2 syl cR crg wcel cI cvv wcel wa cR cI
    cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d eqcomd eqtrd reu2eqd
  $.
$}
${
  $( GOD1TEXT:228763:229244 $)
  $d i g $.
  $d i R $.
  $d i I $.
  $d g R $.
  $d g I $.
  gd-standard-unit-vector-family-is-a-basis-of-the-coordinate-module $p |- ( (
    R e. Ring /\ I e. _V ) -> ( ( R unitVec I ) LIndF ( R freeLMod I ) /\ ( (
    LSpan ` ( R freeLMod I ) ) ` ran ( R unitVec I ) ) = ( Base ` ( R freeLMod
    I ) ) ) ) $=
    cR crg wcel cI cvv wcel wa cR cI cuvc co cR cI cfrlm co clindf wbr cR cI
    cuvc co crn cR cI cfrlm co clspn cfv cfv cR cI cfrlm co cbs cfv wceq wa cR
    cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval wf1o cR crg wcel cI cvv wcel wa cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf1o cR cI cfrlm co cbs cfv cR cI cfrlm co
    cbs cfv cid cR cI cfrlm co cbs cfv cres wf1o cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cid cR cI cfrlm co cbs cfv cres wf1o cR crg wcel cI cvv
    wcel wa cR cI cfrlm co cbs cfv f1oi a1i cR crg wcel cI cvv wcel wa cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cfrlm
    co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cid cR cI cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa vg
    cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom
    cR cI cuvc co wceq cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv
    cI cuvc co ccom cR cI cuvc co wceq vg cR cI cfrlm co csca cfv cI cfrlm co
    cR cI cfrlm co clmhm co cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR
    cI cfrlm co cbs cfv cres vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval
    wceq vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co
    vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co vg cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval wceq id coeq1d eqeq1d vg cv cid
    cR cI cfrlm co cbs cfv cres wceq vg cv cR cI cfrlm co csca cfv cI cuvc co
    ccom cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co
    ccom cR cI cuvc co vg cv cid cR cI cfrlm co cbs cfv cres wceq vg cv cid cR
    cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co vg cv cid cR
    cI cfrlm co cbs cfv cres wceq id coeq1d eqeq1d cR crg wcel cI cvv wcel wa
    cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc
    co wf w3a vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq
    vg cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co wreu cR crg
    wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm
    co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR cI
    cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI
    cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co cR cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cR cI cfrlm co cR cI cfrlm co csca cfv cI cuvc co vg
    cR cI cfrlm co csca cfv cI cfrlm co cI cvv cR cI cfrlm co csca cfv eqid cR
    cI cfrlm co csca cfv cI cfrlm co eqid cR cI cfrlm co csca cfv cI cuvc co
    eqid cR cI cfrlm co cbs cfv eqid frlmup4 syl cR crg wcel cI cvv wcel wa cR
    cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co
    wf w3a cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf
    cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv
    wcel simpr cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    3jca cR cI cuvc co cI cR cI cfrlm co
    gd-linear-evaluation-map-is-a-module-homomorphism syl cR crg wcel cI cvv
    wcel wa cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI cfrlm co
    clmhm co wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI
    cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI
    cfrlm co clmhm co wcel cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR cI cfrlm co cbs cfv cR cI cfrlm co cR cI cfrlm co cbs cfv eqid
    idlmhm syl cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co clmhm
    co cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cid cR cI
    cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI
    cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm cR crg wcel cI cvv wcel
    wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR cvv
    wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel
    wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl
    cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co
    eqid frlmsca syl2anc oveq1d oveq1d eleq2d mpbid cR crg wcel cI cvv wcel wa
    vi cI cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cuvc co ccom cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co
    cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom wf cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom cI wfn cR crg wcel cI cvv wcel wa cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf cI cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cI cR cI cfrlm co cbs cfv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv
    wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm
    co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI
    cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid
    cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co
    cI cR cI cfrlm co
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs
    cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d mpbid cR crg wcel
    cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg wcel cI cvv wcel wa
    cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid cI cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co fco syl2anc cI cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom ffn syl cR crg wcel cI cvv wcel wa cI cR
    cI cfrlm co cbs cfv cR cI cuvc co wf cR cI cuvc co cI wfn cR cI cfrlm co
    cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cI cR cI cfrlm co cbs cfv
    cR cI cuvc co ffn syl cR crg wcel cI cvv wcel wa vi cv cI wcel wa vi cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom cfv vi cv cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cfv vi cv cR cI cuvc co cfv cR crg wcel cI cvv
    wcel wa vi cv cI wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf vi cv cI wcel vi cv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cfv vi cv
    cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa vi cv cI wcel
    simpl cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR
    cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv
    eqid uvcff cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg
    wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv
    wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg
    wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl
    cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv
    cR cI cfrlm co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI
    eqidd cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d
    mpbid cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs
    cR crg wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel
    cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR
    crg wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel
    simpl cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI
    cvv cvv cR cI cfrlm co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid syl
    cR crg wcel cI cvv wcel wa vi cv cI wcel simpr cI cR cI cfrlm co csca cfv
    cI cfrlm co cbs cfv vi cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co fvco3 syl2anc cR crg wcel cI cvv wcel wa
    vi cv cI wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co
    cbs cfv cR cI cuvc co wf w3a vi cv cI wcel vi cv cR cI cfrlm co csca cfv
    cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv vi cv cR cI
    cuvc co cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg wcel
    cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf w3a cR crg wcel cI cvv wcel wa vi cv cI wcel simpl cR
    crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR
    cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR
    cI cfrlm co cbs cfv eqid uvcff 3jca syl cR crg wcel cI cvv wcel wa vi cv
    cI wcel simpr cR cI cuvc co cI vi cv cR cI cfrlm co
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    eqtrd eqfnfvd cR crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co
    cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cid cR cI cfrlm co cbs cfv cres cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co wceq
    cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cI
    cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cR cI cfrlm
    co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cR crg wcel cI cvv wcel wa
    cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cR cI
    cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR cR cI cfrlm co
    csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR
    cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg wcel cR cvv
    wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel cI cvv wcel
    simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca syl2anc
    oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg wcel cI cvv wcel wa cR
    cI cfrlm co cbs cfv eqidd feq123d mpbid cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co fcoi2 syl cR crg wcel cI cvv wcel wa cR cI
    cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d eqcomd eqtrd reu2eqd cR crg wcel cI cvv wcel wa cR cI cfrlm
    co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR crg wcel cI cvv
    wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel
    cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel
    wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI
    cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg
    elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI
    cfrlm co eqid frlmsca syl2anc oveq1d fveq2d eqcomd cR crg wcel cI cvv wcel
    wa cR cI cfrlm co cbs cfv eqidd f1oeq123d mpbird cR crg wcel cI cvv wcel
    wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI
    cuvc co wf w3a cR cI cuvc co cR cI cfrlm co clindf wbr cR cI cuvc co crn
    cR cI cfrlm co clspn cfv cfv cR cI cfrlm co cbs cfv wceq wa cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval wf1o wb cR crg wcel cI cvv wcel wa cR cI cfrlm co
    clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI
    cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr
    cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc
    co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI
    cuvc co cI cR cI cfrlm co
    gd-generating-independent-family-is-basis-iff-coefficient-evaluation-is-bijective
    syl mpbird
  $.
$}
${
  $( GOD1TEXT:228763:229244 $)
  $d i g $.
  $d i R $.
  $d i I $.
  $d i X $.
  $d g R $.
  $d g I $.
  $d g X $.
  gd-sum-of-standard-unit-vectors-with-tuple-entries-reconstructs-tuple $p |-
    ( ( ( R e. Ring /\ I e. _V ) /\ X e. ( Base ` ( R freeLMod I ) ) ) -> ( (
    R freeLMod I ) gsum ( X oF ( .s ` ( R freeLMod I ) ) ( R unitVec I ) ) ) =
    X ) $=
    cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval cfv cR cI cfrlm co cX cR cI cuvc co cR cI
    cfrlm co cvsca cfv cof co cgsu co cX cR crg wcel cI cvv wcel wa cX cR cI
    cfrlm co cbs cfv wcel wa cX cR cI cfrlm co csca cfv cI cfrlm co cbs cfv
    wcel cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv cR cI cfrlm co cX
    cR cI cuvc co cR cI cfrlm co cvsca cfv cof co cgsu co wceq cR crg wcel cI
    cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cfrlm co cbs cfv cR crg wcel cI cvv wcel wa cX cR
    cI cfrlm co cbs cfv wcel simpr cR crg wcel cI cvv wcel wa cX cR cI cfrlm
    co cbs cfv wcel wa cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv wceq cR crg wcel cI cvv wcel wa cX
    cR cI cfrlm co cbs cfv wcel simpl cR crg wcel cI cvv wcel wa cR cI cfrlm
    co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d fveq2d syl eleqtrd cR cI cuvc co cX cI cR cI cfrlm co
    gd-linear-evaluation-value-is-sum-of-scalar-multiples syl cR crg wcel cI
    cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cfv cX cid cR cI cfrlm co cbs cfv cres cfv cX cR crg
    wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cid cR cI cfrlm co cbs cfv cres cR crg wcel cI
    cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cR crg wcel cI cvv wcel wa
    cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR cI cfrlm co cbs cfv
    cres wceq cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel simpl
    cR crg wcel cI cvv wcel wa vg cv cR cI cfrlm co csca cfv cI cuvc co ccom
    cR cI cuvc co wceq cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm
    co csca cfv cI cuvc co ccom cR cI cuvc co wceq cid cR cI cfrlm co cbs cfv
    cres cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq vg cR cI
    cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cid cR cI cfrlm co cbs cfv cres vg cv cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI cfrlm co csca cfv cI
    cuvc co ccom cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co
    csca cfv cI cuvc co ccom cR cI cuvc co vg cv cR cI cuvc co cI cR cI cfrlm
    co cgd-lineval wceq vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co vg cv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval wceq id coeq1d eqeq1d vg cv cid cR cI cfrlm co cbs cfv cres
    wceq vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cid cR cI cfrlm co cbs
    cfv cres cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co vg cv cid
    cR cI cfrlm co cbs cfv cres wceq vg cv cid cR cI cfrlm co cbs cfv cres cR
    cI cfrlm co csca cfv cI cuvc co vg cv cid cR cI cfrlm co cbs cfv cres wceq
    id coeq1d eqeq1d cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI
    cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a vg cv cR cI cfrlm
    co csca cfv cI cuvc co ccom cR cI cuvc co wceq vg cR cI cfrlm co csca cfv
    cI cfrlm co cR cI cfrlm co clmhm co wreu cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf
    cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv
    wcel simpr cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    3jca cR cI cuvc co cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cR cI
    cfrlm co cR cI cfrlm co csca cfv cI cuvc co vg cR cI cfrlm co csca cfv cI
    cfrlm co cI cvv cR cI cfrlm co csca cfv eqid cR cI cfrlm co csca cfv cI
    cfrlm co eqid cR cI cfrlm co csca cfv cI cuvc co eqid cR cI cfrlm co cbs
    cfv eqid frlmup4 syl cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel
    cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cfrlm co cR cI
    cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm
    co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI
    cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid
    cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co
    cI cR cI cfrlm co gd-linear-evaluation-map-is-a-module-homomorphism syl cR
    crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR
    cI cfrlm co clmhm co wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co
    csca cfv cI cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel
    wa cR cI cfrlm co clmod wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm
    co cR cI cfrlm co clmhm co wcel cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR cI cfrlm co cbs cfv cR cI cfrlm co cR cI cfrlm co cbs cfv
    eqid idlmhm syl cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co
    clmhm co cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cid
    cR cI cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cR cI cfrlm co cR
    cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d oveq1d eleq2d mpbid cR crg wcel cI cvv wcel
    wa vi cI cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm
    co csca cfv cI cuvc co ccom wf cR cI cuvc co cI cR cI cfrlm co cgd-lineval
    cR cI cfrlm co csca cfv cI cuvc co ccom cI wfn cR crg wcel cI cvv wcel wa
    cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI
    cuvc co cI cR cI cfrlm co cgd-lineval wf cI cR cI cfrlm co csca cfv cI
    cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cI cR cI cfrlm co
    cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf cR crg wcel cI cvv wcel wa cR cI cfrlm co
    clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI
    cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr
    cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc
    co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI
    cuvc co cI cR cI cfrlm co
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs
    cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d mpbid cR crg wcel
    cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg wcel cI cvv wcel wa
    cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid cI cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co fco syl2anc cI cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom ffn syl cR crg wcel cI cvv wcel wa cI cR
    cI cfrlm co cbs cfv cR cI cuvc co wf cR cI cuvc co cI wfn cR cI cfrlm co
    cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cI cR cI cfrlm co cbs cfv
    cR cI cuvc co ffn syl cR crg wcel cI cvv wcel wa vi cv cI wcel wa vi cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom cfv vi cv cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cfv vi cv cR cI cuvc co cfv cR crg wcel cI cvv
    wcel wa vi cv cI wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf vi cv cI wcel vi cv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cfv vi cv
    cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa vi cv cI wcel
    simpl cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR
    cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv
    eqid uvcff cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg
    wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv
    wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg
    wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl
    cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv
    cR cI cfrlm co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI
    eqidd cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d
    mpbid cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs
    cR crg wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel
    cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR
    crg wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel
    simpl cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI
    cvv cvv cR cI cfrlm co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid syl
    cR crg wcel cI cvv wcel wa vi cv cI wcel simpr cI cR cI cfrlm co csca cfv
    cI cfrlm co cbs cfv vi cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co fvco3 syl2anc cR crg wcel cI cvv wcel wa
    vi cv cI wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co
    cbs cfv cR cI cuvc co wf w3a vi cv cI wcel vi cv cR cI cfrlm co csca cfv
    cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv vi cv cR cI
    cuvc co cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg wcel
    cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf w3a cR crg wcel cI cvv wcel wa vi cv cI wcel simpl cR
    crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR
    cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR
    cI cfrlm co cbs cfv eqid uvcff 3jca syl cR crg wcel cI cvv wcel wa vi cv
    cI wcel simpr cR cI cuvc co cI vi cv cR cI cfrlm co
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    eqtrd eqfnfvd cR crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co
    cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cid cR cI cfrlm co cbs cfv cres cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co wceq
    cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cI
    cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cR cI cfrlm
    co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cR crg wcel cI cvv wcel wa
    cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cR cI
    cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR cR cI cfrlm co
    csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR
    cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg wcel cR cvv
    wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel cI cvv wcel
    simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca syl2anc
    oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg wcel cI cvv wcel wa cR
    cI cfrlm co cbs cfv eqidd feq123d mpbid cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co fcoi2 syl cR crg wcel cI cvv wcel wa cR cI
    cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d eqcomd eqtrd reu2eqd syl fveq1d cR crg wcel cI cvv wcel wa
    cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cfrlm co cbs cfv wcel cX cR cI
    cfrlm co cbs cfv wcel cX cid cR cI cfrlm co cbs cfv cres cfv cX wceq cR
    crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel simpr cR crg wcel
    cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel simpr cX cR cI cfrlm co cbs
    cfv wcel cX cid cR cI cfrlm co cbs cfv cres cfv cX wceq cX cR cI cfrlm co
    cbs cfv wcel cR cI cfrlm co cbs cfv cX fvresi adantr syl2anc eqtrd eqtr3d
  $.
$}
${
  $( GOD1TEXT:228763:229244 $)
  $d i g $.
  $d i R $.
  $d i I $.
  $d i X $.
  $d g R $.
  $d g I $.
  $d g X $.
  gd-standard-basis-coordinate-tuple-of-vector-is-the-vector-itself $p |- ( (
    ( R e. Ring /\ I e. _V ) /\ X e. ( Base ` ( R freeLMod I ) ) ) -> ( `'
    GodLinearEval ( ( R freeLMod I ) , I , ( R unitVec I ) ) ` X ) = X ) $=
    cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval ccnv cfv cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval ccnv
    cfv cX cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cfv cX cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval ccnv cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs
    cfv wcel wa cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv cX cid cR
    cI cfrlm co cbs cfv cres cfv cX cR crg wcel cI cvv wcel wa cX cR cI cfrlm
    co cbs cfv wcel wa cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR
    cI cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs
    cfv wcel wa cR crg wcel cI cvv wcel wa cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cid cR cI cfrlm co cbs cfv cres wceq cR crg wcel cI cvv wcel
    wa cX cR cI cfrlm co cbs cfv wcel simpl cR crg wcel cI cvv wcel wa vg cv
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cR
    cI cuvc co wceq cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI
    cuvc co ccom cR cI cuvc co wceq vg cR cI cfrlm co csca cfv cI cfrlm co cR
    cI cfrlm co clmhm co cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR cI
    cfrlm co cbs cfv cres vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval
    wceq vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co
    vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co vg cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval wceq id coeq1d eqeq1d vg cv cid
    cR cI cfrlm co cbs cfv cres wceq vg cv cR cI cfrlm co csca cfv cI cuvc co
    ccom cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co
    ccom cR cI cuvc co vg cv cid cR cI cfrlm co cbs cfv cres wceq vg cv cid cR
    cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co vg cv cid cR
    cI cfrlm co cbs cfv cres wceq id coeq1d eqeq1d cR crg wcel cI cvv wcel wa
    cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc
    co wf w3a vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq
    vg cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co wreu cR crg
    wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm
    co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR cI
    cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI
    cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co cR cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cR cI cfrlm co cR cI cfrlm co csca cfv cI cuvc co vg
    cR cI cfrlm co csca cfv cI cfrlm co cI cvv cR cI cfrlm co csca cfv eqid cR
    cI cfrlm co csca cfv cI cfrlm co eqid cR cI cfrlm co csca cfv cI cuvc co
    eqid cR cI cfrlm co cbs cfv eqid frlmup4 syl cR crg wcel cI cvv wcel wa cR
    cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co
    wf w3a cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf
    cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv
    wcel simpr cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    3jca cR cI cuvc co cI cR cI cfrlm co
    gd-linear-evaluation-map-is-a-module-homomorphism syl cR crg wcel cI cvv
    wcel wa cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI cfrlm co
    clmhm co wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI
    cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI
    cfrlm co clmhm co wcel cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR cI cfrlm co cbs cfv cR cI cfrlm co cR cI cfrlm co cbs cfv eqid
    idlmhm syl cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co clmhm
    co cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cid cR cI
    cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI
    cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm cR crg wcel cI cvv wcel
    wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR cvv
    wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel
    wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl
    cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co
    eqid frlmsca syl2anc oveq1d oveq1d eleq2d mpbid cR crg wcel cI cvv wcel wa
    vi cI cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cuvc co ccom cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co
    cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom wf cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom cI wfn cR crg wcel cI cvv wcel wa cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf cI cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cI cR cI cfrlm co cbs cfv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv
    wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm
    co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI
    cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid
    cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co
    cI cR cI cfrlm co
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs
    cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d mpbid cR crg wcel
    cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg wcel cI cvv wcel wa
    cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid cI cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co fco syl2anc cI cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom ffn syl cR crg wcel cI cvv wcel wa cI cR
    cI cfrlm co cbs cfv cR cI cuvc co wf cR cI cuvc co cI wfn cR cI cfrlm co
    cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cI cR cI cfrlm co cbs cfv
    cR cI cuvc co ffn syl cR crg wcel cI cvv wcel wa vi cv cI wcel wa vi cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom cfv vi cv cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cfv vi cv cR cI cuvc co cfv cR crg wcel cI cvv
    wcel wa vi cv cI wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf vi cv cI wcel vi cv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cfv vi cv
    cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa vi cv cI wcel
    simpl cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR
    cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv
    eqid uvcff cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg
    wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv
    wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg
    wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl
    cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv
    cR cI cfrlm co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI
    eqidd cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d
    mpbid cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs
    cR crg wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel
    cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR
    crg wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel
    simpl cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI
    cvv cvv cR cI cfrlm co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid syl
    cR crg wcel cI cvv wcel wa vi cv cI wcel simpr cI cR cI cfrlm co csca cfv
    cI cfrlm co cbs cfv vi cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co fvco3 syl2anc cR crg wcel cI cvv wcel wa
    vi cv cI wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co
    cbs cfv cR cI cuvc co wf w3a vi cv cI wcel vi cv cR cI cfrlm co csca cfv
    cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv vi cv cR cI
    cuvc co cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg wcel
    cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf w3a cR crg wcel cI cvv wcel wa vi cv cI wcel simpl cR
    crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR
    cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR
    cI cfrlm co cbs cfv eqid uvcff 3jca syl cR crg wcel cI cvv wcel wa vi cv
    cI wcel simpr cR cI cuvc co cI vi cv cR cI cfrlm co
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    eqtrd eqfnfvd cR crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co
    cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cid cR cI cfrlm co cbs cfv cres cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co wceq
    cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cI
    cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cR cI cfrlm
    co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cR crg wcel cI cvv wcel wa
    cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cR cI
    cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR cR cI cfrlm co
    csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR
    cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg wcel cR cvv
    wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel cI cvv wcel
    simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca syl2anc
    oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg wcel cI cvv wcel wa cR
    cI cfrlm co cbs cfv eqidd feq123d mpbid cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co fcoi2 syl cR crg wcel cI cvv wcel wa cR cI
    cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d eqcomd eqtrd reu2eqd syl fveq1d cR crg wcel cI cvv wcel wa
    cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cfrlm co cbs cfv wcel cX cR cI
    cfrlm co cbs cfv wcel cX cid cR cI cfrlm co cbs cfv cres cfv cX wceq cR
    crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel simpr cR crg wcel
    cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel simpr cX cR cI cfrlm co cbs
    cfv wcel cX cid cR cI cfrlm co cbs cfv cres cfv cX wceq cX cR cI cfrlm co
    cbs cfv wcel cR cI cfrlm co cbs cfv cX fvresi adantr syl2anc eqtrd fveq2d
    cR crg wcel cI cvv wcel wa cX cR cI cfrlm co cbs cfv wcel wa cR cI cfrlm
    co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval wf1o cX cR cI cfrlm co csca cfv cI cfrlm co cbs
    cfv wcel cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval ccnv cfv cX wceq cR crg wcel cI cvv wcel wa
    cX cR cI cfrlm co cbs cfv wcel wa cR crg wcel cI cvv wcel wa cR cI cfrlm
    co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval wf1o cR crg wcel cI cvv wcel wa cX cR cI cfrlm co
    cbs cfv wcel simpl cR crg wcel cI cvv wcel wa cR cI cfrlm co csca cfv cI
    cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval wf1o cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cid cR cI
    cfrlm co cbs cfv cres wf1o cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv
    cid cR cI cfrlm co cbs cfv cres wf1o cR crg wcel cI cvv wcel wa cR cI
    cfrlm co cbs cfv f1oi a1i cR crg wcel cI cvv wcel wa cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR cI
    cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa vg cv cR cI cfrlm co csca
    cfv cI cuvc co ccom cR cI cuvc co wceq cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq cid
    cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co ccom cR cI
    cuvc co wceq vg cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm
    co cR cI cuvc co cI cR cI cfrlm co cgd-lineval cid cR cI cfrlm co cbs cfv
    cres vg cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co vg cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval wceq vg cv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co vg cv cR cI cuvc
    co cI cR cI cfrlm co cgd-lineval wceq id coeq1d eqeq1d vg cv cid cR cI
    cfrlm co cbs cfv cres wceq vg cv cR cI cfrlm co csca cfv cI cuvc co ccom
    cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co ccom cR
    cI cuvc co vg cv cid cR cI cfrlm co cbs cfv cres wceq vg cv cid cR cI
    cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI cuvc co vg cv cid cR cI
    cfrlm co cbs cfv cres wceq id coeq1d eqeq1d cR crg wcel cI cvv wcel wa cR
    cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co
    wf w3a vg cv cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cuvc co wceq vg
    cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co wreu cR crg
    wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm
    co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR cI
    cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI
    cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co cR cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cR cI cfrlm co cR cI cfrlm co csca cfv cI cuvc co vg
    cR cI cfrlm co csca cfv cI cfrlm co cI cvv cR cI cfrlm co csca cfv eqid cR
    cI cfrlm co csca cfv cI cfrlm co eqid cR cI cfrlm co csca cfv cI cuvc co
    eqid cR cI cfrlm co cbs cfv eqid frlmup4 syl cR crg wcel cI cvv wcel wa cR
    cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co
    wf w3a cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf
    cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv
    wcel simpr cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    3jca cR cI cuvc co cI cR cI cfrlm co
    gd-linear-evaluation-map-is-a-module-homomorphism syl cR crg wcel cI cvv
    wcel wa cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI cfrlm co
    clmhm co wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co csca cfv cI
    cfrlm co cR cI cfrlm co clmhm co wcel cR crg wcel cI cvv wcel wa cR cI
    cfrlm co clmod wcel cid cR cI cfrlm co cbs cfv cres cR cI cfrlm co cR cI
    cfrlm co clmhm co wcel cR cR cI cfrlm co cI cvv cR cI cfrlm co eqid
    frlmlmod cR cI cfrlm co cbs cfv cR cI cfrlm co cR cI cfrlm co cbs cfv eqid
    idlmhm syl cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co clmhm
    co cR cI cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm co cid cR cI
    cfrlm co cbs cfv cres cR crg wcel cI cvv wcel wa cR cI cfrlm co cR cI
    cfrlm co csca cfv cI cfrlm co cR cI cfrlm co clmhm cR crg wcel cI cvv wcel
    wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR cvv
    wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel
    wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl
    cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co
    eqid frlmsca syl2anc oveq1d oveq1d eleq2d mpbid cR crg wcel cI cvv wcel wa
    vi cI cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv
    cI cuvc co ccom cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co
    cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca
    cfv cI cuvc co ccom wf cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom cI wfn cR crg wcel cI cvv wcel wa cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co
    cI cR cI cfrlm co cgd-lineval wf cI cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cI cR cI cfrlm co cbs cfv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv
    wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf w3a cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval wf cR crg wcel cI cvv wcel wa cR cI cfrlm co clmod
    wcel cI cvv wcel cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm
    co cI cvv cR cI cfrlm co eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI
    cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid
    cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff 3jca cR cI cuvc co
    cI cR cI cfrlm co
    gd-linear-evaluation-is-function-from-coefficients-to-vectors syl cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI
    cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co
    cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff
    cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs
    cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d mpbid cR crg wcel
    cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co
    cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg wcel cI cvv wcel wa
    cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv
    wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR
    cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv
    wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex
    syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm
    co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid cI cR cI cfrlm co csca
    cfv cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cI cR cI
    cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co fco syl2anc cI cR
    cI cfrlm co cbs cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI
    cfrlm co csca cfv cI cuvc co ccom ffn syl cR crg wcel cI cvv wcel wa cI cR
    cI cfrlm co cbs cfv cR cI cuvc co wf cR cI cuvc co cI wfn cR cI cfrlm co
    cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cI cR cI cfrlm co cbs cfv
    cR cI cuvc co ffn syl cR crg wcel cI cvv wcel wa vi cv cI wcel wa vi cv cR
    cI cuvc co cI cR cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc
    co ccom cfv vi cv cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI
    cR cI cfrlm co cgd-lineval cfv vi cv cR cI cuvc co cfv cR crg wcel cI cvv
    wcel wa vi cv cI wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf vi cv cI wcel vi cv cR cI cuvc co cI cR
    cI cfrlm co cgd-lineval cR cI cfrlm co csca cfv cI cuvc co ccom cfv vi cv
    cR cI cfrlm co csca cfv cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co
    cgd-lineval cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg
    wcel cI cvv wcel wa cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa vi cv cI wcel
    simpl cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cI cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR
    cI cfrlm co csca cfv cI cuvc co wf cR crg wcel cI cvv wcel wa cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cI cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cuvc co wf cR cI cfrlm co cbs cfv cR cR cI cuvc co cI cvv cR
    cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR cI cfrlm co cbs cfv
    eqid uvcff cR crg wcel cI cvv wcel wa cI cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co cbs cfv cR cI cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg
    wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv
    wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg
    wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl
    cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv
    cR cI cfrlm co eqid frlmsca syl2anc oveq1d cR crg wcel cI cvv wcel wa cI
    eqidd cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv eqidd feq123d
    mpbid cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI cfrlm co
    csca cfv cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co cI cR crg
    wcel cI cvv wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs
    cR crg wcel cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel
    cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR
    crg wcel cI cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel
    simpl cR crg elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI
    cvv cvv cR cI cfrlm co eqid frlmsca syl2anc oveq1d fveq2d feq3d mpbid syl
    cR crg wcel cI cvv wcel wa vi cv cI wcel simpr cI cR cI cfrlm co csca cfv
    cI cfrlm co cbs cfv vi cv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cR
    cI cfrlm co csca cfv cI cuvc co fvco3 syl2anc cR crg wcel cI cvv wcel wa
    vi cv cI wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co
    cbs cfv cR cI cuvc co wf w3a vi cv cI wcel vi cv cR cI cfrlm co csca cfv
    cI cuvc co cfv cR cI cuvc co cI cR cI cfrlm co cgd-lineval cfv vi cv cR cI
    cuvc co cfv wceq cR crg wcel cI cvv wcel wa vi cv cI wcel wa cR crg wcel
    cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf w3a cR crg wcel cI cvv wcel wa vi cv cI wcel simpl cR
    crg wcel cI cvv wcel wa cR cI cfrlm co clmod wcel cI cvv wcel cI cR cI
    cfrlm co cbs cfv cR cI cuvc co wf cR cR cI cfrlm co cI cvv cR cI cfrlm co
    eqid frlmlmod cR crg wcel cI cvv wcel simpr cR cI cfrlm co cbs cfv cR cR
    cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid cR
    cI cfrlm co cbs cfv eqid uvcff 3jca syl cR crg wcel cI cvv wcel wa vi cv
    cI wcel simpr cR cI cuvc co cI vi cv cR cI cfrlm co
    gd-linear-evaluation-of-unit-coefficient-recovers-selected-vector syl2anc
    eqtrd eqfnfvd cR crg wcel cI cvv wcel wa cid cR cI cfrlm co cbs cfv cres
    cR cI cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co
    cR cI cuvc co cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co wf cid cR cI cfrlm co cbs cfv cres cR cI
    cfrlm co csca cfv cI cuvc co ccom cR cI cfrlm co csca cfv cI cuvc co wceq
    cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI cuvc co wf cI
    cR cI cfrlm co cbs cfv cR cI cfrlm co csca cfv cI cuvc co wf cR cI cfrlm
    co cbs cfv cR cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI
    cfrlm co eqid cR cI cfrlm co cbs cfv eqid uvcff cR crg wcel cI cvv wcel wa
    cI cI cR cI cfrlm co cbs cfv cR cI cfrlm co cbs cfv cR cI cuvc co cR cI
    cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR cR cI cfrlm co
    csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI cvv wcel cR cR
    cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg wcel cR cvv
    wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel cI cvv wcel
    simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca syl2anc
    oveq1d cR crg wcel cI cvv wcel wa cI eqidd cR crg wcel cI cvv wcel wa cR
    cI cfrlm co cbs cfv eqidd feq123d mpbid cI cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cuvc co fcoi2 syl cR crg wcel cI cvv wcel wa cR cI
    cuvc co cR cI cfrlm co csca cfv cI cuvc co cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cuvc cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d eqcomd eqtrd reu2eqd cR crg wcel cI cvv wcel wa cR cI cfrlm
    co cbs cfv cR cI cfrlm co csca cfv cI cfrlm co cbs cfv cR crg wcel cI cvv
    wcel wa cR cI cfrlm co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel
    cI cvv wcel wa cR cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel
    wa cR cvv wcel cI cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI
    cvv wcel wa cR crg wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg
    elex syl cR crg wcel cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI
    cfrlm co eqid frlmsca syl2anc oveq1d fveq2d eqcomd cR crg wcel cI cvv wcel
    wa cR cI cfrlm co cbs cfv eqidd f1oeq123d mpbird syl cR crg wcel cI cvv
    wcel wa cX cR cI cfrlm co cbs cfv wcel wa cX cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv cR crg wcel cI cvv wcel wa cX cR cI
    cfrlm co cbs cfv wcel simpr cR crg wcel cI cvv wcel wa cX cR cI cfrlm co
    cbs cfv wcel wa cR crg wcel cI cvv wcel wa cR cI cfrlm co cbs cfv cR cI
    cfrlm co csca cfv cI cfrlm co cbs cfv wceq cR crg wcel cI cvv wcel wa cX
    cR cI cfrlm co cbs cfv wcel simpl cR crg wcel cI cvv wcel wa cR cI cfrlm
    co cR cI cfrlm co csca cfv cI cfrlm co cbs cR crg wcel cI cvv wcel wa cR
    cR cI cfrlm co csca cfv cI cfrlm cR crg wcel cI cvv wcel wa cR cvv wcel cI
    cvv wcel cR cR cI cfrlm co csca cfv wceq cR crg wcel cI cvv wcel wa cR crg
    wcel cR cvv wcel cR crg wcel cI cvv wcel simpl cR crg elex syl cR crg wcel
    cI cvv wcel simpr cR cR cI cfrlm co cI cvv cvv cR cI cfrlm co eqid frlmsca
    syl2anc oveq1d fveq2d syl eleqtrd cR cI cfrlm co csca cfv cI cfrlm co cbs
    cfv cR cI cfrlm co cbs cfv cX cR cI cuvc co cI cR cI cfrlm co cgd-lineval
    f1ocnvfv1 syl2anc eqtr3d
  $.
$}
${
  $( GOD1TEXT:228763:229244 $)
  gd-standard-coordinate-module-has-a-finite-basis-on-finite-index-set $p |- (
    ( R e. Ring /\ I e. Fin ) -> ( ran ( R unitVec I ) e. Fin /\ ran ( R
    unitVec I ) e. ( LBasis ` ( R freeLMod I ) ) ) ) $=
    cR crg wcel cI cfn wcel wa cR cI cuvc co crn cfn wcel cR cI cuvc co crn cR
    cI cfrlm co clbs cfv wcel cR crg wcel cI cfn wcel wa cI cR cI cfrlm co cbs
    cfv cR cI cuvc co wf cI cfn wcel cR cI cuvc co crn cfn wcel cR crg wcel cI
    cfn wcel wa cR crg wcel cI cvv wcel wa cI cR cI cfrlm co cbs cfv cR cI
    cuvc co wf cR crg wcel cI cfn wcel wa cR crg wcel cI cvv wcel cR crg wcel
    cI cfn wcel simpl cR crg wcel cI cfn wcel wa cI cfn wcel cI cvv wcel cR
    crg wcel cI cfn wcel simpr cI cfn elex syl jca cR cI cfrlm co cbs cfv cR
    cR cI cuvc co cI cvv cR cI cfrlm co cR cI cuvc co eqid cR cI cfrlm co eqid
    cR cI cfrlm co cbs cfv eqid uvcff syl cR crg wcel cI cfn wcel simpr cI cR
    cI cfrlm co cbs cfv cR cI cuvc co rnffi syl2anc cR crg wcel cI cfn wcel wa
    cR crg wcel cI cvv wcel wa cR cI cuvc co crn cR cI cfrlm co clbs cfv wcel
    cR crg wcel cI cfn wcel wa cR crg wcel cI cvv wcel cR crg wcel cI cfn wcel
    simpl cR crg wcel cI cfn wcel wa cI cfn wcel cI cvv wcel cR crg wcel cI
    cfn wcel simpr cI cfn elex syl jca cR cR cI cuvc co cR cI cfrlm co cI cR
    cI cfrlm co clbs cfv cvv cR cI cfrlm co eqid cR cI cuvc co eqid cR cI
    cfrlm co clbs cfv eqid frlmlbs syl jca
  $.
$}
