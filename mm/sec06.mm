$c GodLaw GodAssoc GodComm GodNeutral GodLeftInv GodRightInv GodInv GodInvertible $.

wgd-law $a wff GodLaw ( F , B ) $.
$( GOD1TEXT:3154:3503 $)
df-gd-law $a |- ( GodLaw ( F , B ) <-> ( B e. _V /\ F : ( B X. B ) --> B ) ) $.

wgd-assoc $a wff GodAssoc ( F , B ) $.
${
  $d x y z $.  $d x y z B $.  $d x y z F $.
  $( GOD1TEXT:3770:3967 $)
  df-gd-assoc $a |- ( GodAssoc ( F , B ) <-> A. x e. B A. y e. B A. z e. B
    ( x F ( y F z ) ) = ( ( x F y ) F z ) ) $.
$}

wgd-comm $a wff GodComm ( F , B ) $.
${
  $d x y B $.  $d x y F $.
  $( GOD1TEXT:5324:5527 $)
  df-gd-comm $a |- ( GodComm ( F , B ) <-> A. x e. B A. y e. B ( x F y ) = ( y F x ) ) $.
$}

wgd-neutral $a wff GodNeutral ( E , F , B ) $.
${
  $d x B $.  $d x E $.  $d x F $.
  $( GOD1TEXT:8218:8497 $)
  df-gd-neutral $a |- ( GodNeutral ( E , F , B ) <-> ( E e. B /\ A. x e. B
    ( ( E F x ) = x /\ ( x F E ) = x ) ) ) $.
$}

wgd-leftinv $a wff GodLeftInv ( U , A , E , F , B ) $.
$( GOD1TEXT:11792:12266 $)
df-gd-leftinv $a |- ( GodLeftInv ( U , A , E , F , B ) <->
  ( U e. B /\ ( U F A ) = E ) ) $.

wgd-rightinv $a wff GodRightInv ( U , A , E , F , B ) $.
$( GOD1TEXT:11792:12266 $)
df-gd-rightinv $a |- ( GodRightInv ( U , A , E , F , B ) <->
  ( U e. B /\ ( A F U ) = E ) ) $.

wgd-inv $a wff GodInv ( U , A , E , F , B ) $.
$( GOD1TEXT:11792:12266 $)
df-gd-inv $a |- ( GodInv ( U , A , E , F , B ) <->
  ( GodLeftInv ( U , A , E , F , B ) /\ GodRightInv ( U , A , E , F , B ) ) ) $.

wgd-invertible $a wff GodInvertible ( A , E , F , B ) $.
${
  $d u A $.  $d u B $.  $d u E $.  $d u F $.
  $( GOD1TEXT:12267:12359 $)
  df-gd-invertible $a |- ( GodInvertible ( A , E , F , B ) <-> E. u e. B
    GodInv ( u , A , E , F , B ) ) $.
$}
${
  gd-lawcl.law $e |- GodLaw ( F , B ) $.
  gd-lawcl.x $e |- A e. B $.
  gd-lawcl.y $e |- C e. B $.
  $( GOD1TEXT:3154:3503 $)
  gd-lawcl $p |- ( A F C ) e. B $=
    cA cB wcel cC cB wcel wa cA cC cF co cB wcel cA cB wcel cC cB wcel
    gd-lawcl.x gd-lawcl.y pm3.2i cA cC cB cB cB cF cB cvv wcel cB cB cxp cB cF
    wf cB cF wgd-law cB cvv wcel cB cB cxp cB cF wf wa gd-lawcl.law cB cF
    df-gd-law mpbi simpri fovcl ax-mp
  $.
$}
${
  $d x A $.
  $d x B $.
  $d x E $.
  $d x F $.
  gd-neutral-left.n $e |- GodNeutral ( E , F , B ) $.
  gd-neutral-left.a $e |- A e. B $.
  $( GOD1TEXT:8218:8497 $)
  gd-neutral-left $p |- ( E F A ) = A $=
    cA cB wcel cE vx cv cF co vx cv wceq vx cB wral wa cE cA cF co cA wceq cA
    cB wcel cE vx cv cF co vx cv wceq vx cB wral gd-neutral-left.a cE vx cv cF
    co vx cv wceq vx cv cE cF co vx cv wceq wa vx cB wral cE vx cv cF co vx cv
    wceq vx cB wral cE cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co vx cv
    wceq wa vx cB wral cB cE cF wgd-neutral cE cB wcel cE vx cv cF co vx cv
    wceq vx cv cE cF co vx cv wceq wa vx cB wral wa gd-neutral-left.n vx cB cE
    cF df-gd-neutral mpbi simpri cE vx cv cF co vx cv wceq vx cv cE cF co vx
    cv wceq wa cE vx cv cF co vx cv wceq vx cB cE vx cv cF co vx cv wceq vx cv
    cE cF co vx cv wceq simpl ralimi ax-mp pm3.2i cE vx cv cF co vx cv wceq cE
    cA cF co cA wceq vx cA cB vx cv cA wceq cE vx cv cF co cE cA cF co vx cv
    cA vx cv cA cE cF oveq2 vx cv cA wceq id eqeq12d rspcva ax-mp
  $.
$}
${
  $d x A $.
  $d x B $.
  $d x E $.
  $d x F $.
  gd-neutral-right.n $e |- GodNeutral ( E , F , B ) $.
  gd-neutral-right.a $e |- A e. B $.
  $( GOD1TEXT:8218:8497 $)
  gd-neutral-right $p |- ( A F E ) = A $=
    cA cB wcel vx cv cE cF co vx cv wceq vx cB wral wa cA cE cF co cA wceq cA
    cB wcel vx cv cE cF co vx cv wceq vx cB wral gd-neutral-right.a cE vx cv
    cF co vx cv wceq vx cv cE cF co vx cv wceq wa vx cB wral vx cv cE cF co vx
    cv wceq vx cB wral cE cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co vx
    cv wceq wa vx cB wral cB cE cF wgd-neutral cE cB wcel cE vx cv cF co vx cv
    wceq vx cv cE cF co vx cv wceq wa vx cB wral wa gd-neutral-right.n vx cB
    cE cF df-gd-neutral mpbi simpri cE vx cv cF co vx cv wceq vx cv cE cF co
    vx cv wceq wa vx cv cE cF co vx cv wceq vx cB cE vx cv cF co vx cv wceq vx
    cv cE cF co vx cv wceq simpr ralimi ax-mp pm3.2i vx cv cE cF co vx cv wceq
    cA cE cF co cA wceq vx cA cB vx cv cA wceq vx cv cE cF co cA cE cF co vx
    cv cA vx cv cA cE cF oveq1 vx cv cA wceq id eqeq12d rspcva ax-mp
  $.
$}
${
  $d x B $.
  $d x F $.
  $d x L $.
  $d x R $.
  gd-neutral-unique.l $e |- GodNeutral ( L , F , B ) $.
  gd-neutral-unique.r $e |- GodNeutral ( R , F , B ) $.
  $( GOD1TEXT:8498:8593 $)
  $( GOD1PRF:8593:8961 $)
  gd-neutral-unique $p |- L = R $=
    cL cR cF co cL cR cL cB wcel vx cv cR cF co vx cv wceq vx cB wral wa cL cR
    cF co cL wceq cL cB wcel vx cv cR cF co vx cv wceq vx cB wral cL cB wcel
    cL vx cv cF co vx cv wceq vx cv cL cF co vx cv wceq wa vx cB wral cB cL cF
    wgd-neutral cL cB wcel cL vx cv cF co vx cv wceq vx cv cL cF co vx cv wceq
    wa vx cB wral wa gd-neutral-unique.l vx cB cL cF df-gd-neutral mpbi simpli
    cR vx cv cF co vx cv wceq vx cv cR cF co vx cv wceq wa vx cB wral vx cv cR
    cF co vx cv wceq vx cB wral cR cB wcel cR vx cv cF co vx cv wceq vx cv cR
    cF co vx cv wceq wa vx cB wral cB cR cF wgd-neutral cR cB wcel cR vx cv cF
    co vx cv wceq vx cv cR cF co vx cv wceq wa vx cB wral wa
    gd-neutral-unique.r vx cB cR cF df-gd-neutral mpbi simpri cR vx cv cF co
    vx cv wceq vx cv cR cF co vx cv wceq wa vx cv cR cF co vx cv wceq vx cB cR
    vx cv cF co vx cv wceq vx cv cR cF co vx cv wceq simpr ralimi ax-mp pm3.2i
    vx cv cR cF co vx cv wceq cL cR cF co cL wceq vx cL cB vx cv cL wceq vx cv
    cR cF co cL cR cF co vx cv cL vx cv cL cR cF oveq1 vx cv cL wceq id
    eqeq12d rspcva ax-mp cR cB wcel cL vx cv cF co vx cv wceq vx cB wral wa cL
    cR cF co cR wceq cR cB wcel cL vx cv cF co vx cv wceq vx cB wral cR cB
    wcel cR vx cv cF co vx cv wceq vx cv cR cF co vx cv wceq wa vx cB wral cB
    cR cF wgd-neutral cR cB wcel cR vx cv cF co vx cv wceq vx cv cR cF co vx
    cv wceq wa vx cB wral wa gd-neutral-unique.r vx cB cR cF df-gd-neutral
    mpbi simpli cL vx cv cF co vx cv wceq vx cv cL cF co vx cv wceq wa vx cB
    wral cL vx cv cF co vx cv wceq vx cB wral cL cB wcel cL vx cv cF co vx cv
    wceq vx cv cL cF co vx cv wceq wa vx cB wral cB cL cF wgd-neutral cL cB
    wcel cL vx cv cF co vx cv wceq vx cv cL cF co vx cv wceq wa vx cB wral wa
    gd-neutral-unique.l vx cB cL cF df-gd-neutral mpbi simpri cL vx cv cF co
    vx cv wceq vx cv cL cF co vx cv wceq wa cL vx cv cF co vx cv wceq vx cB cL
    vx cv cF co vx cv wceq vx cv cL cF co vx cv wceq simpl ralimi ax-mp pm3.2i
    cL vx cv cF co vx cv wceq cL cR cF co cR wceq vx cR cB vx cv cR wceq cL vx
    cv cF co cL cR cF co vx cv cR vx cv cR cL cF oveq2 vx cv cR wceq id
    eqeq12d rspcva ax-mp eqtr3i
  $.
$}
${
  $d x y z $.
  $d x y z B $.
  $d x y z F $.
  $d x y z X $.
  $d x y z Y $.
  $d x y z Z $.
  gd-assoc-value.assoc $e |- GodAssoc ( F , B ) $.
  gd-assoc-value.x $e |- X e. B $.
  gd-assoc-value.y $e |- Y e. B $.
  gd-assoc-value.z $e |- Z e. B $.
  $( GOD1TEXT:3770:3967 $)
  gd-assoc-value $p |- ( X F ( Y F Z ) ) = ( ( X F Y ) F Z ) $=
    vx cv vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co wceq vz cB
    wral vy cB wral vx cB wral cX cY cZ cF co cF co cX cY cF co cZ cF co wceq
    cB cF wgd-assoc vx cv vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF
    co wceq vz cB wral vy cB wral vx cB wral gd-assoc-value.assoc vx vy vz cB
    cF df-gd-assoc mpbi cX cB wcel cY cB wcel cZ cB wcel vx cv vy cv vz cv cF
    co cF co vx cv vy cv cF co vz cv cF co wceq vz cB wral vy cB wral vx cB
    wral cX cY cZ cF co cF co cX cY cF co cZ cF co wceq wi gd-assoc-value.x
    gd-assoc-value.y gd-assoc-value.z vx cv vy cv vz cv cF co cF co vx cv vy
    cv cF co vz cv cF co wceq cX cY cZ cF co cF co cX cY cF co cZ cF co wceq
    cX vy cv vz cv cF co cF co cX vy cv cF co vz cv cF co wceq cX cY vz cv cF
    co cF co cX cY cF co vz cv cF co wceq vx vy vz cX cY cZ cB cB cB vx cv cX
    wceq vx cv vy cv vz cv cF co cF co cX vy cv vz cv cF co cF co vx cv vy cv
    cF co vz cv cF co cX vy cv cF co vz cv cF co vx cv cX wceq vx cv cX vy cv
    vz cv cF co vy cv vz cv cF co cF vx cv cX wceq id vx cv cX wceq vy cv vy
    cv vz cv vz cv cF vx cv cX wceq vy cv eqidd vx cv cX wceq vz cv eqidd
    oveq12d oveq12d vx cv cX wceq vx cv vy cv cF co cX vy cv cF co vz cv vz cv
    cF vx cv cX wceq vx cv cX vy cv vy cv cF vx cv cX wceq id vx cv cX wceq vy
    cv eqidd oveq12d vx cv cX wceq vz cv eqidd oveq12d eqeq12d vy cv cY wceq
    cX vy cv vz cv cF co cF co cX cY vz cv cF co cF co cX vy cv cF co vz cv cF
    co cX cY cF co vz cv cF co vy cv cY wceq cX cX vy cv vz cv cF co cY vz cv
    cF co cF vy cv cY wceq cX eqidd vy cv cY wceq vy cv cY vz cv vz cv cF vy
    cv cY wceq id vy cv cY wceq vz cv eqidd oveq12d oveq12d vy cv cY wceq cX
    vy cv cF co cX cY cF co vz cv vz cv cF vy cv cY wceq cX cX vy cv cY cF vy
    cv cY wceq cX eqidd vy cv cY wceq id oveq12d vy cv cY wceq vz cv eqidd
    oveq12d eqeq12d vz cv cZ wceq cX cY vz cv cF co cF co cX cY cZ cF co cF co
    cX cY cF co vz cv cF co cX cY cF co cZ cF co vz cv cZ wceq cX cX cY vz cv
    cF co cY cZ cF co cF vz cv cZ wceq cX eqidd vz cv cZ wceq cY cY vz cv cZ
    cF vz cv cZ wceq cY eqidd vz cv cZ wceq id oveq12d oveq12d vz cv cZ wceq
    cX cY cF co cX cY cF co vz cv cZ cF vz cv cZ wceq cX cX cY cY cF vz cv cZ
    wceq cX eqidd vz cv cZ wceq cY eqidd oveq12d vz cv cZ wceq id oveq12d
    eqeq12d rspc3v mp3an ax-mp
  $.
$}
${
  $d x y $.
  $d x y B $.
  $d x y F $.
  $d x y X $.
  $d x y Y $.
  gd-comm-value.comm $e |- GodComm ( F , B ) $.
  gd-comm-value.x $e |- X e. B $.
  gd-comm-value.y $e |- Y e. B $.
  $( GOD1TEXT:5324:5527 $)
  gd-comm-value $p |- ( X F Y ) = ( Y F X ) $=
    vx cv vy cv cF co vy cv vx cv cF co wceq vy cB wral vx cB wral cX cY cF co
    cY cX cF co wceq cB cF wgd-comm vx cv vy cv cF co vy cv vx cv cF co wceq
    vy cB wral vx cB wral gd-comm-value.comm vx vy cB cF df-gd-comm mpbi cX cB
    wcel cY cB wcel wa vx cv vy cv cF co vy cv vx cv cF co wceq vy cB wral vx
    cB wral cX cY cF co cY cX cF co wceq wi cX cB wcel cY cB wcel
    gd-comm-value.x gd-comm-value.y pm3.2i vx cv vy cv cF co vy cv vx cv cF co
    wceq cX cY cF co cY cX cF co wceq cX vy cv cF co vy cv cX cF co wceq vx vy
    cX cY cB cB vx cv cX wceq vx cv vy cv cF co cX vy cv cF co vy cv vx cv cF
    co vy cv cX cF co vx cv cX wceq vx cv cX vy cv vy cv cF vx cv cX wceq id
    vx cv cX wceq vy cv eqidd oveq12d vx cv cX wceq vy cv vy cv vx cv cX cF vx
    cv cX wceq vy cv eqidd vx cv cX wceq id oveq12d eqeq12d vy cv cY wceq cX
    vy cv cF co cX cY cF co vy cv cX cF co cY cX cF co vy cv cY wceq cX cX vy
    cv cY cF vy cv cY wceq cX eqidd vy cv cY wceq id oveq12d vy cv cY wceq vy
    cv cY cX cX cF vy cv cY wceq id vy cv cY wceq cX eqidd oveq12d eqeq12d
    rspc2v ax-mp ax-mp
  $.
$}
${
  $d x y z $.
  $d x y z A $.
  $d x y z B $.
  $d x y z F $.
  $d x y z L $.
  $d x y z R $.
  $d x E $.
  gd-reflections-equal.assoc $e |- GodAssoc ( F , B ) $.
  gd-reflections-equal.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-reflections-equal.a $e |- A e. B $.
  gd-reflections-equal.l $e |- GodLeftInv ( L , A , E , F , B ) $.
  gd-reflections-equal.r $e |- GodRightInv ( R , A , E , F , B ) $.
  $( GOD1TEXT:13917:14355 $)
  $( GOD1PRF:14355:15253 $)
  gd-reflections-equal $p |- R = L $=
    cR cL cA cF co cR cF co cL cA cR cF co cF co cL cE cR cF co cR cL cA cF co
    cR cF co cR cB cE cF gd-reflections-equal.neutral cR cB wcel cA cR cF co
    cE wceq cA cB cR cE cF wgd-rightinv cR cB wcel cA cR cF co cE wceq wa
    gd-reflections-equal.r cA cB cR cE cF df-gd-rightinv mpbi simpli
    gd-neutral-left cL cA cF co cR cF co cE cR cF co cL cA cF co cE cR cF cL
    cB wcel cL cA cF co cE wceq cA cB cL cE cF wgd-leftinv cL cB wcel cL cA cF
    co cE wceq wa gd-reflections-equal.l cA cB cL cE cF df-gd-leftinv mpbi
    simpri oveq1i eqcomi eqtr3i cL cA cR cF co cF co cL cA cF co cR cF co cB
    cF cL cA cR gd-reflections-equal.assoc cL cB wcel cL cA cF co cE wceq cA
    cB cL cE cF wgd-leftinv cL cB wcel cL cA cF co cE wceq wa
    gd-reflections-equal.l cA cB cL cE cF df-gd-leftinv mpbi simpli
    gd-reflections-equal.a cR cB wcel cA cR cF co cE wceq cA cB cR cE cF
    wgd-rightinv cR cB wcel cA cR cF co cE wceq wa gd-reflections-equal.r cA
    cB cR cE cF df-gd-rightinv mpbi simpli gd-assoc-value eqcomi cL cA cR cF
    co cF co cL cE cF co cL cA cR cF co cE cL cF cR cB wcel cA cR cF co cE
    wceq cA cB cR cE cF wgd-rightinv cR cB wcel cA cR cF co cE wceq wa
    gd-reflections-equal.r cA cB cR cE cF df-gd-rightinv mpbi simpri oveq2i cL
    cB cE cF gd-reflections-equal.neutral cL cB wcel cL cA cF co cE wceq cA cB
    cL cE cF wgd-leftinv cL cB wcel cL cA cF co cE wceq wa
    gd-reflections-equal.l cA cB cL cE cF df-gd-leftinv mpbi simpli
    gd-neutral-right eqtri 3eqtri
  $.
$}
${
  gd-reflection-flip.a $e |- A e. B $.
  gd-reflection-flip.inv $e |- GodInv ( U , A , E , F , B ) $.
  $( GOD1TEXT:15627:15881 $)
  $( GOD1PRF:15882:16504 $)
  gd-reflection-flip $p |- GodInv ( A , U , E , F , B ) $=
    cU cB cA cE cF wgd-inv cU cB cA cE cF wgd-leftinv cU cB cA cE cF
    wgd-rightinv wa cU cB cA cE cF wgd-leftinv cU cB cA cE cF wgd-rightinv cU
    cB cA cE cF wgd-leftinv cA cB wcel cA cU cF co cE wceq wa cA cB wcel cA cU
    cF co cE wceq gd-reflection-flip.a cU cB wcel cA cU cF co cE wceq cA cB cU
    cE cF wgd-rightinv cU cB wcel cA cU cF co cE wceq wa cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE
    cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-reflection-flip.inv cA cB
    cU cE cF df-gd-inv mpbi simpri cA cB cU cE cF df-gd-rightinv mpbi simpri
    pm3.2i cU cB cA cE cF df-gd-leftinv mpbir cU cB cA cE cF wgd-rightinv cA
    cB wcel cU cA cF co cE wceq wa cA cB wcel cU cA cF co cE wceq
    gd-reflection-flip.a cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-reflection-flip.inv cA cB cU
    cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpri
    pm3.2i cU cB cA cE cF df-gd-rightinv mpbir pm3.2i cU cB cA cE cF df-gd-inv
    mpbir
  $.
$}
${
  $d x y z $.
  $d x y z B $.
  $d x y z F $.
  $d x y z A $.
  $d x y z C $.
  $d x y z U $.
  $d x y z V $.
  $d x E $.
  gd-product-reflection.law $e |- GodLaw ( F , B ) $.
  gd-product-reflection.assoc $e |- GodAssoc ( F , B ) $.
  gd-product-reflection.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-product-reflection.a $e |- A e. B $.
  gd-product-reflection.c $e |- C e. B $.
  gd-product-reflection.i $e |- GodInv ( U , A , E , F , B ) $.
  gd-product-reflection.j $e |- GodInv ( V , C , E , F , B ) $.
  $( GOD1TEXT:15627:15881 $)
  $( GOD1PRF:15882:16504 $)
  gd-product-reflection $p |- GodInv ( ( V F U ) , ( A F C ) , E , F , B ) $=
    cA cC cF co cB cV cU cF co cE cF wgd-inv cA cC cF co cB cV cU cF co cE cF
    wgd-leftinv cA cC cF co cB cV cU cF co cE cF wgd-rightinv wa cA cC cF co
    cB cV cU cF co cE cF wgd-leftinv cA cC cF co cB cV cU cF co cE cF
    wgd-rightinv cA cC cF co cB cV cU cF co cE cF wgd-leftinv cV cU cF co cB
    wcel cV cU cF co cA cC cF co cF co cE wceq wa cV cU cF co cB wcel cV cU cF
    co cA cC cF co cF co cE wceq cV cB cU cF gd-product-reflection.law cV cB
    wcel cV cC cF co cE wceq cC cB cV cE cF wgd-leftinv cV cB wcel cV cC cF co
    cE wceq wa cC cB cV cE cF wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV
    cE cF wgd-inv cC cB cV cE cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa
    gd-product-reflection.j cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE
    cF df-gd-leftinv mpbi simpli cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-product-reflection.i cA cB
    cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-lawcl cV cU cF co cA cC cF co cF co cV cC cF co cE cV cU cF co cA cC cF
    co cF co cV cE cC cF co cF co cV cC cF co cV cU cF co cA cC cF co cF co cV
    cU cA cF co cC cF co cF co cV cE cC cF co cF co cV cU cF co cA cC cF co cF
    co cV cU cA cC cF co cF co cF co cV cU cA cF co cC cF co cF co cV cU cA cC
    cF co cF co cF co cV cU cF co cA cC cF co cF co cB cF cV cU cA cC cF co
    gd-product-reflection.assoc cV cB wcel cV cC cF co cE wceq cC cB cV cE cF
    wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF wgd-leftinv
    cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-product-reflection.j cC cB
    cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi simpli cU
    cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF
    co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB
    cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-product-reflection.i cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE
    cF df-gd-leftinv mpbi simpli cA cB cC cF gd-product-reflection.law
    gd-product-reflection.a gd-product-reflection.c gd-lawcl gd-assoc-value
    eqcomi cU cA cC cF co cF co cU cA cF co cC cF co cV cF cB cF cU cA cC
    gd-product-reflection.assoc cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-product-reflection.i cA cB
    cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-product-reflection.a gd-product-reflection.c gd-assoc-value oveq2i
    eqtri cU cA cF co cC cF co cE cC cF co cV cF cU cA cF co cE cC cF cU cB
    wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF co
    cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU
    cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-product-reflection.i cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE
    cF df-gd-leftinv mpbi simpri oveq1i oveq2i eqtri cE cC cF co cC cV cF cC
    cB cE cF gd-product-reflection.neutral gd-product-reflection.c
    gd-neutral-left oveq2i eqtri cV cB wcel cV cC cF co cE wceq cC cB cV cE cF
    wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF wgd-leftinv
    cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-product-reflection.j cC cB
    cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi simpri
    eqtri pm3.2i cA cC cF co cB cV cU cF co cE cF df-gd-leftinv mpbir cA cC cF
    co cB cV cU cF co cE cF wgd-rightinv cV cU cF co cB wcel cA cC cF co cV cU
    cF co cF co cE wceq wa cV cU cF co cB wcel cA cC cF co cV cU cF co cF co
    cE wceq cV cB cU cF gd-product-reflection.law cV cB wcel cV cC cF co cE
    wceq cC cB cV cE cF wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV
    cE cF wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB
    cV cE cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa
    gd-product-reflection.j cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE
    cF df-gd-leftinv mpbi simpli cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-product-reflection.i cA cB
    cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-lawcl cA cC cF co cV cU cF co cF co cA cU cF co cE cA cC cF co cV cU cF
    co cF co cA cE cF co cU cF co cA cU cF co cA cC cF co cV cU cF co cF co cA
    cC cV cF co cF co cU cF co cA cE cF co cU cF co cA cC cF co cV cU cF co cF
    co cA cC cF co cV cF co cU cF co cA cC cV cF co cF co cU cF co cB cF cA cC
    cF co cV cU gd-product-reflection.assoc cA cB cC cF
    gd-product-reflection.law gd-product-reflection.a gd-product-reflection.c
    gd-lawcl cV cB wcel cV cC cF co cE wceq cC cB cV cE cF wgd-leftinv cV cB
    wcel cV cC cF co cE wceq wa cC cB cV cE cF wgd-leftinv cC cB cV cE cF
    wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE cF wgd-leftinv cC cB cV cE
    cF wgd-rightinv wa gd-product-reflection.j cC cB cV cE cF df-gd-inv mpbi
    simpli cC cB cV cE cF df-gd-leftinv mpbi simpli cU cB wcel cU cA cF co cE
    wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU
    cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB
    cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-product-reflection.i cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE
    cF df-gd-leftinv mpbi simpli gd-assoc-value cA cC cF co cV cF co cA cC cV
    cF co cF co cU cF cA cC cV cF co cF co cA cC cF co cV cF co cB cF cA cC cV
    gd-product-reflection.assoc gd-product-reflection.a
    gd-product-reflection.c cV cB wcel cV cC cF co cE wceq cC cB cV cE cF
    wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF wgd-leftinv
    cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-product-reflection.j cC cB
    cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi simpli
    gd-assoc-value eqcomi oveq1i eqtri cA cC cV cF co cF co cA cE cF co cU cF
    cC cV cF co cE cA cF cV cB wcel cC cV cF co cE wceq cC cB cV cE cF
    wgd-rightinv cV cB wcel cC cV cF co cE wceq wa cC cB cV cE cF wgd-leftinv
    cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-product-reflection.j cC cB
    cV cE cF df-gd-inv mpbi simpri cC cB cV cE cF df-gd-rightinv mpbi simpri
    oveq2i oveq1i eqtri cA cE cF co cA cU cF cA cB cE cF
    gd-product-reflection.neutral gd-product-reflection.a gd-neutral-right
    oveq1i eqtri cU cB wcel cA cU cF co cE wceq cA cB cU cE cF wgd-rightinv cU
    cB wcel cA cU cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF
    wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE
    cF wgd-rightinv wa gd-product-reflection.i cA cB cU cE cF df-gd-inv mpbi
    simpri cA cB cU cE cF df-gd-rightinv mpbi simpri eqtri pm3.2i cA cC cF co
    cB cV cU cF co cE cF df-gd-rightinv mpbir pm3.2i cA cC cF co cB cV cU cF
    co cE cF df-gd-inv mpbir
  $.
$}
${
  $d x y z $.
  $d x y z B $.
  $d x y z F $.
  $d x y z A $.
  $d x y z C $.
  $d x y z U $.
  $d x y z X $.
  $d x E $.
  gd-left-solution.law $e |- GodLaw ( F , B ) $.
  gd-left-solution.assoc $e |- GodAssoc ( F , B ) $.
  gd-left-solution.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-left-solution.a $e |- A e. B $.
  gd-left-solution.b $e |- C e. B $.
  gd-left-solution.x $e |- X e. B $.
  gd-left-solution.inv $e |- GodInv ( U , A , E , F , B ) $.
  $( GOD1TEXT:17087:17277 $)
  $( GOD1PRF:17278:17624 $)
  gd-left-solution $p |- ( ( A F X ) = C <-> X = ( U F C ) ) $=
    cA cX cF co cC wceq cX cU cC cF co wceq cA cX cF co cC wceq cU cA cX cF co
    cF co cU cC cF co wceq cX cU cC cF co wceq cA cX cF co cC cU cF oveq2 cU
    cA cX cF co cF co cU cC cF co wceq cX cU cC cF co wceq cX cU cC cF co wceq
    cU cA cX cF co cF co cX cU cC cF co cU cA cX cF co cF co cE cX cF co cX cU
    cA cX cF co cF co cU cA cF co cX cF co cE cX cF co cB cF cU cA cX
    gd-left-solution.assoc cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-left-solution.inv cA cB cU
    cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-left-solution.a gd-left-solution.x gd-assoc-value cU cA cF co cE cX cF
    cU cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA
    cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA
    cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv
    wa gd-left-solution.inv cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE
    cF df-gd-leftinv mpbi simpri oveq1i eqtri cX cB cE cF
    gd-left-solution.neutral gd-left-solution.x gd-neutral-left eqtri eqeq1i
    cX cU cC cF co wceq id sylbi syl cX cU cC cF co wceq cA cX cF co cA cU cC
    cF co cF co wceq cA cX cF co cC wceq cX cU cC cF co wceq cA cX cF co cA cU
    cC cF co cF co wceq cA cX cF co cA cU cC cF co cF co wceq cX cU cC cF co
    cA cF oveq2 cA cX cF co cA cU cC cF co cF co wceq id syl cA cX cF co cA cU
    cC cF co cF co wceq cA cX cF co cC wceq cA cU cC cF co cF co cC cA cX cF
    co cA cU cC cF co cF co cE cC cF co cC cA cU cC cF co cF co cA cU cF co cC
    cF co cE cC cF co cB cF cA cU cC gd-left-solution.assoc gd-left-solution.a
    cU cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA
    cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA
    cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv
    wa gd-left-solution.inv cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE
    cF df-gd-leftinv mpbi simpli gd-left-solution.b gd-assoc-value cA cU cF co
    cE cC cF cU cB wcel cA cU cF co cE wceq cA cB cU cE cF wgd-rightinv cU cB
    wcel cA cU cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF
    wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE
    cF wgd-rightinv wa gd-left-solution.inv cA cB cU cE cF df-gd-inv mpbi
    simpri cA cB cU cE cF df-gd-rightinv mpbi simpri oveq1i eqtri cC cB cE cF
    gd-left-solution.neutral gd-left-solution.b gd-neutral-left eqtri eqeq2i
    bicomi sylibr impbii
  $.
$}
${
  $d x y z $.
  $d x y z A $.
  $d x y z B $.
  $d x y z F $.
  $d x y z L $.
  $d x y z R $.
  $d x E $.
  gd-reflection-from-sides.assoc $e |- GodAssoc ( F , B ) $.
  gd-reflection-from-sides.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-reflection-from-sides.a $e |- A e. B $.
  gd-reflection-from-sides.l $e |- GodLeftInv ( L , A , E , F , B ) $.
  gd-reflection-from-sides.r $e |- GodRightInv ( R , A , E , F , B ) $.
  $( GOD1TEXT:13917:14355 $)
  $( GOD1PRF:14355:15253 $)
  gd-reflection-from-sides $p |- GodInv ( L , A , E , F , B ) $=
    cA cB cL cE cF wgd-inv cA cB cL cE cF wgd-leftinv cA cB cL cE cF
    wgd-rightinv wa cA cB cL cE cF wgd-leftinv cA cB cL cE cF wgd-rightinv
    gd-reflection-from-sides.l cA cB cL cE cF wgd-rightinv cL cB wcel cA cL cF
    co cE wceq wa cL cB wcel cA cL cF co cE wceq cL cB wcel cL cA cF co cE
    wceq cA cB cL cE cF wgd-leftinv cL cB wcel cL cA cF co cE wceq wa
    gd-reflection-from-sides.l cA cB cL cE cF df-gd-leftinv mpbi simpli cA cR
    cF co cA cL cF co cE cR cL cA cF cA cB cR cE cF cL
    gd-reflection-from-sides.assoc gd-reflection-from-sides.neutral
    gd-reflection-from-sides.a gd-reflection-from-sides.l
    gd-reflection-from-sides.r gd-reflections-equal oveq2i cR cB wcel cA cR cF
    co cE wceq cA cB cR cE cF wgd-rightinv cR cB wcel cA cR cF co cE wceq wa
    gd-reflection-from-sides.r cA cB cR cE cF df-gd-rightinv mpbi simpri
    eqtr3i pm3.2i cA cB cL cE cF df-gd-rightinv mpbir pm3.2i cA cB cL cE cF
    df-gd-inv mpbir
  $.
$}
${
  $d x y z $.
  $d x y z A $.
  $d x y z B $.
  $d x y z C $.
  $d x y z U $.
  $d x y z F $.
  $d x E $.
  gd-left-solution-witness.law $e |- GodLaw ( F , B ) $.
  gd-left-solution-witness.assoc $e |- GodAssoc ( F , B ) $.
  gd-left-solution-witness.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-left-solution-witness.a $e |- A e. B $.
  gd-left-solution-witness.b $e |- C e. B $.
  gd-left-solution-witness.inv $e |- GodInv ( U , A , E , F , B ) $.
  $( GOD1TEXT:17087:17277 $)
  $( GOD1PRF:17278:17624 $)
  gd-left-solution-witness $p |- ( ( U F C ) e. B /\ ( A F ( U F C ) ) = C )
    $=
    cU cC cF co cB wcel cA cU cC cF co cF co cC wceq cU cB cC cF
    gd-left-solution-witness.law cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-left-solution-witness.inv cA
    cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-left-solution-witness.b gd-lawcl cA cU cC cF co cF co cC wceq cU cC cF
    co cU cC cF co wceq cU cC cF co eqid cA cB cC cU cE cF cU cC cF co
    gd-left-solution-witness.law gd-left-solution-witness.assoc
    gd-left-solution-witness.neutral gd-left-solution-witness.a
    gd-left-solution-witness.b cU cB cC cF gd-left-solution-witness.law cU cB
    wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF co
    cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU
    cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-left-solution-witness.inv cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU
    cE cF df-gd-leftinv mpbi simpli gd-left-solution-witness.b gd-lawcl
    gd-left-solution-witness.inv gd-left-solution mpbir pm3.2i
  $.
$}
${
  $d x y z $.
  $d x y z A $.
  $d x y z B $.
  $d x y z C $.
  $d x y z F $.
  $d x y z U $.
  $d x y z V $.
  $d x E $.
  gd-comm-product-reflection.law $e |- GodLaw ( F , B ) $.
  gd-comm-product-reflection.assoc $e |- GodAssoc ( F , B ) $.
  gd-comm-product-reflection.comm $e |- GodComm ( F , B ) $.
  gd-comm-product-reflection.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-comm-product-reflection.a $e |- A e. B $.
  gd-comm-product-reflection.c $e |- C e. B $.
  gd-comm-product-reflection.i $e |- GodInv ( U , A , E , F , B ) $.
  gd-comm-product-reflection.j $e |- GodInv ( V , C , E , F , B ) $.
  $( GOD1TEXT:16504:17086 $)
  gd-comm-product-reflection $p |- GodInv ( ( U F V ) , ( A F C ) , E , F , B
    ) $=
    cA cC cF co cB cU cV cF co cE cF wgd-inv cA cC cF co cB cU cV cF co cE cF
    wgd-leftinv cA cC cF co cB cU cV cF co cE cF wgd-rightinv wa cA cC cF co
    cB cU cV cF co cE cF wgd-leftinv cA cC cF co cB cU cV cF co cE cF
    wgd-rightinv cA cC cF co cB cU cV cF co cE cF wgd-leftinv cU cV cF co cB
    wcel cU cV cF co cA cC cF co cF co cE wceq wa cU cV cF co cB wcel cU cV cF
    co cA cC cF co cF co cE wceq cU cB cV cF gd-comm-product-reflection.law cU
    cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF
    co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB
    cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-comm-product-reflection.i cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU
    cE cF df-gd-leftinv mpbi simpli cV cB wcel cV cC cF co cE wceq cC cB cV cE
    cF wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE
    cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-comm-product-reflection.j
    cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi
    simpli gd-lawcl cV cU cF co cA cC cF co cF co cU cV cF co cA cC cF co cF
    co cE cV cU cF co cU cV cF co cA cC cF co cF cB cF cV cU
    gd-comm-product-reflection.comm cV cB wcel cV cC cF co cE wceq cC cB cV cE
    cF wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE
    cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-comm-product-reflection.j
    cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi
    simpli cU cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB
    wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF
    wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE
    cF wgd-rightinv wa gd-comm-product-reflection.i cA cB cU cE cF df-gd-inv
    mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli gd-comm-value oveq1i
    cV cU cF co cB wcel cV cU cF co cA cC cF co cF co cE wceq cA cC cF co cB
    cV cU cF co cE cF wgd-leftinv cV cU cF co cB wcel cV cU cF co cA cC cF co
    cF co cE wceq wa cA cC cF co cB cV cU cF co cE cF wgd-leftinv cA cC cF co
    cB cV cU cF co cE cF wgd-rightinv cA cC cF co cB cV cU cF co cE cF wgd-inv
    cA cC cF co cB cV cU cF co cE cF wgd-leftinv cA cC cF co cB cV cU cF co cE
    cF wgd-rightinv wa cA cB cC cU cE cF cV gd-comm-product-reflection.law
    gd-comm-product-reflection.assoc gd-comm-product-reflection.neutral
    gd-comm-product-reflection.a gd-comm-product-reflection.c
    gd-comm-product-reflection.i gd-comm-product-reflection.j
    gd-product-reflection cA cC cF co cB cV cU cF co cE cF df-gd-inv mpbi
    simpli cA cC cF co cB cV cU cF co cE cF df-gd-leftinv mpbi simpri eqtr3i
    pm3.2i cA cC cF co cB cU cV cF co cE cF df-gd-leftinv mpbir cA cC cF co cB
    cU cV cF co cE cF wgd-rightinv cU cV cF co cB wcel cA cC cF co cU cV cF co
    cF co cE wceq wa cU cV cF co cB wcel cA cC cF co cU cV cF co cF co cE wceq
    cU cB cV cF gd-comm-product-reflection.law cU cB wcel cU cA cF co cE wceq
    cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE
    cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU
    cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-comm-product-reflection.i cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU
    cE cF df-gd-leftinv mpbi simpli cV cB wcel cV cC cF co cE wceq cC cB cV cE
    cF wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE
    cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-comm-product-reflection.j
    cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi
    simpli gd-lawcl cA cC cF co cV cU cF co cF co cA cC cF co cU cV cF co cF
    co cE cV cU cF co cU cV cF co cA cC cF co cF cB cF cV cU
    gd-comm-product-reflection.comm cV cB wcel cV cC cF co cE wceq cC cB cV cE
    cF wgd-leftinv cV cB wcel cV cC cF co cE wceq wa cC cB cV cE cF
    wgd-leftinv cC cB cV cE cF wgd-rightinv cC cB cV cE cF wgd-inv cC cB cV cE
    cF wgd-leftinv cC cB cV cE cF wgd-rightinv wa gd-comm-product-reflection.j
    cC cB cV cE cF df-gd-inv mpbi simpli cC cB cV cE cF df-gd-leftinv mpbi
    simpli cU cB wcel cU cA cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB
    wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv cA cB cU cE cF
    wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE
    cF wgd-rightinv wa gd-comm-product-reflection.i cA cB cU cE cF df-gd-inv
    mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli gd-comm-value oveq2i
    cV cU cF co cB wcel cA cC cF co cV cU cF co cF co cE wceq cA cC cF co cB
    cV cU cF co cE cF wgd-rightinv cV cU cF co cB wcel cA cC cF co cV cU cF co
    cF co cE wceq wa cA cC cF co cB cV cU cF co cE cF wgd-leftinv cA cC cF co
    cB cV cU cF co cE cF wgd-rightinv cA cC cF co cB cV cU cF co cE cF wgd-inv
    cA cC cF co cB cV cU cF co cE cF wgd-leftinv cA cC cF co cB cV cU cF co cE
    cF wgd-rightinv wa cA cB cC cU cE cF cV gd-comm-product-reflection.law
    gd-comm-product-reflection.assoc gd-comm-product-reflection.neutral
    gd-comm-product-reflection.a gd-comm-product-reflection.c
    gd-comm-product-reflection.i gd-comm-product-reflection.j
    gd-product-reflection cA cC cF co cB cV cU cF co cE cF df-gd-inv mpbi
    simpri cA cC cF co cB cV cU cF co cE cF df-gd-rightinv mpbi simpri eqtr3i
    pm3.2i cA cC cF co cB cU cV cF co cE cF df-gd-rightinv mpbir pm3.2i cA cC
    cF co cB cU cV cF co cE cF df-gd-inv mpbir
  $.
$}
${
  $d x y z $.
  $d x y z B $.
  $d x y z F $.
  $d x y z X $.
  $d x y z Y $.
  $d x y z Z $.
  gd-assoc-imp.assoc $e |- GodAssoc ( F , B ) $.
  $( GOD1TEXT:3770:3967 $)
  gd-assoc-imp $p |- ( ( X e. B /\ Y e. B /\ Z e. B ) -> ( X F ( Y F Z ) ) = (
    ( X F Y ) F Z ) ) $=
    cX cB wcel cY cB wcel cZ cB wcel w3a vx cv vy cv vz cv cF co cF co vx cv
    vy cv cF co vz cv cF co wceq vz cB wral vy cB wral vx cB wral cX cY cZ cF
    co cF co cX cY cF co cZ cF co wceq vx cv vy cv vz cv cF co cF co vx cv vy
    cv cF co vz cv cF co wceq vz cB wral vy cB wral vx cB wral cX cB wcel cY
    cB wcel cZ cB wcel w3a cB cF wgd-assoc vx cv vy cv vz cv cF co cF co vx cv
    vy cv cF co vz cv cF co wceq vz cB wral vy cB wral vx cB wral
    gd-assoc-imp.assoc vx vy vz cB cF df-gd-assoc mpbi a1i vx cv vy cv vz cv
    cF co cF co vx cv vy cv cF co vz cv cF co wceq cX cY cZ cF co cF co cX cY
    cF co cZ cF co wceq cX vy cv vz cv cF co cF co cX vy cv cF co vz cv cF co
    wceq cX cY vz cv cF co cF co cX cY cF co vz cv cF co wceq vx vy vz cX cY
    cZ cB cB cB vx cv cX wceq vx cv vy cv vz cv cF co cF co cX vy cv vz cv cF
    co cF co vx cv vy cv cF co vz cv cF co cX vy cv cF co vz cv cF co vx cv cX
    wceq vx cv cX vy cv vz cv cF co vy cv vz cv cF co cF vx cv cX wceq id vx
    cv cX wceq vy cv vy cv vz cv vz cv cF vx cv cX wceq vy cv eqidd vx cv cX
    wceq vz cv eqidd oveq12d oveq12d vx cv cX wceq vx cv vy cv cF co cX vy cv
    cF co vz cv vz cv cF vx cv cX wceq vx cv cX vy cv vy cv cF vx cv cX wceq
    id vx cv cX wceq vy cv eqidd oveq12d vx cv cX wceq vz cv eqidd oveq12d
    eqeq12d vy cv cY wceq cX vy cv vz cv cF co cF co cX cY vz cv cF co cF co
    cX vy cv cF co vz cv cF co cX cY cF co vz cv cF co vy cv cY wceq cX cX vy
    cv vz cv cF co cY vz cv cF co cF vy cv cY wceq cX eqidd vy cv cY wceq vy
    cv cY vz cv vz cv cF vy cv cY wceq id vy cv cY wceq vz cv eqidd oveq12d
    oveq12d vy cv cY wceq cX vy cv cF co cX cY cF co vz cv vz cv cF vy cv cY
    wceq cX cX vy cv cY cF vy cv cY wceq cX eqidd vy cv cY wceq id oveq12d vy
    cv cY wceq vz cv eqidd oveq12d eqeq12d vz cv cZ wceq cX cY vz cv cF co cF
    co cX cY cZ cF co cF co cX cY cF co vz cv cF co cX cY cF co cZ cF co vz cv
    cZ wceq cX cX cY vz cv cF co cY cZ cF co cF vz cv cZ wceq cX eqidd vz cv
    cZ wceq cY cY vz cv cZ cF vz cv cZ wceq cY eqidd vz cv cZ wceq id oveq12d
    oveq12d vz cv cZ wceq cX cY cF co cX cY cF co vz cv cZ cF vz cv cZ wceq cX
    cX cY cY cF vz cv cZ wceq cX eqidd vz cv cZ wceq cY eqidd oveq12d vz cv cZ
    wceq id oveq12d eqeq12d rspc3v mpd
  $.
$}
${
  $( GOD1TEXT:3968:4183 $)
  gd-fold-start $p |- ( seq 1 ( F , G ) ` 1 ) = ( G ` 1 ) $=
    c1 cz wcel c1 cF cG c1 cseq cfv c1 cG cfv wceq 1z cF cG c1 seq1 ax-mp
  $.
$}
${
  $( GOD1TEXT:3968:4183 $)
  gd-fold-step $p |- ( N e. ( ZZ>= ` 1 ) -> ( seq 1 ( F , G ) ` ( N + 1 ) ) =
    ( ( seq 1 ( F , G ) ` N ) F ( G ` ( N + 1 ) ) ) ) $=
    cF cG c1 cN seqp1
  $.
$}
${
  $d x y z $.
  $d x y z F $.
  $d x y z G $.
  $d x y z M $.
  $d x y z N $.
  $d x y z B $.
  gd-fold-split.law $e |- GodLaw ( F , B ) $.
  gd-fold-split.assoc $e |- GodAssoc ( F , B ) $.
  gd-fold-split.prefix $e |- M e. ( ZZ>= ` 1 ) $.
  gd-fold-split.suffix $e |- N e. ( ZZ>= ` ( M + 1 ) ) $.
  gd-fold-split.family $e |- A. x e. ( 1 ... N ) ( G ` x ) e. B $.
  $( GOD1TEXT:4183:4429 $)
  gd-fold-split $p |- ( seq 1 ( F , G ) ` N ) = ( ( seq 1 ( F , G ) ` M ) F (
    seq ( M + 1 ) ( F , G ) ` N ) ) $=
    wtru cN cF cG c1 cseq cfv cM cF cG c1 cseq cfv cN cF cG cM c1 caddc co
    cseq cfv cF co wceq tru wtru vx vy vz cF cB cG c1 cM cN vx cv cB wcel vy
    cv cB wcel wa vx cv vy cv cF co cB wcel wtru vx cv vy cv cB cB cB cF cB
    cvv wcel cB cB cxp cB cF wf cB cF wgd-law cB cvv wcel cB cB cxp cB cF wf
    wa gd-fold-split.law cB cF df-gd-law mpbi simpri fovcl adantl vx cv cB
    wcel vy cv cB wcel vz cv cB wcel w3a vx cv vy cv cF co vz cv cF co vx cv
    vy cv vz cv cF co cF co wceq wtru vx cv cB wcel vy cv cB wcel vz cv cB
    wcel w3a vx cv vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co cB cF
    vx cv vy cv vz cv gd-fold-split.assoc gd-assoc-imp eqcomd adantl cN cM c1
    caddc co cuz cfv wcel wtru gd-fold-split.suffix a1i cM c1 cuz cfv wcel
    wtru gd-fold-split.prefix a1i vx cv c1 cN cfz co wcel vx cv cG cfv cB wcel
    wtru vx cv cG cfv cB wcel vx c1 cN cfz co wral vx cv c1 cN cfz co wcel vx
    cv cG cfv cB wcel wi gd-fold-split.family vx cv cG cfv cB wcel vx c1 cN
    cfz co rsp ax-mp adantl seqsplit ax-mp
  $.
$}

$c GodPow $.
cgd-pow $a class GodPow ( A , F , N ) $.
$( GOD1TEXT:4429:4730 $)
df-gd-pow $a |- GodPow ( A , F , N ) = ( seq 1 ( F , ( ZZ X. { A } ) ) ` N ) $.
${
  gd-pow-start.a $e |- A e. B $.
  $( GOD1TEXT:4429:4730 $)
  gd-pow-start $p |- GodPow ( A , F , 1 ) = A $=
    cA cF c1 cgd-pow c1 cF cz cA csn cxp c1 cseq cfv c1 cz cA csn cxp cfv cA
    cA cF c1 df-gd-pow cF cz cA csn cxp gd-fold-start c1 cz wcel c1 cz cA csn
    cxp cfv cA wceq 1z cz cA c1 cA cB gd-pow-start.a elexi fvconst2 ax-mp
    3eqtri
  $.
$}
${
  gd-pow-step.a $e |- A e. B $.
  gd-pow-step.n $e |- N e. ( ZZ>= ` 1 ) $.
  $( GOD1TEXT:4429:4730 $)
  gd-pow-step $p |- GodPow ( A , F , ( N + 1 ) ) = ( GodPow ( A , F , N ) F A
    ) $=
    cA cF cN c1 caddc co cgd-pow cN cF cz cA csn cxp c1 cseq cfv cA cF co cA
    cF cN cgd-pow cA cF co cA cF cN c1 caddc co cgd-pow cN cF cz cA csn cxp c1
    cseq cfv cN c1 caddc co cz cA csn cxp cfv cF co cN cF cz cA csn cxp c1
    cseq cfv cA cF co cA cF cN c1 caddc co cgd-pow cN c1 caddc co cF cz cA csn
    cxp c1 cseq cfv cN cF cz cA csn cxp c1 cseq cfv cN c1 caddc co cz cA csn
    cxp cfv cF co cA cF cN c1 caddc co df-gd-pow cN c1 cuz cfv wcel cN c1
    caddc co cF cz cA csn cxp c1 cseq cfv cN cF cz cA csn cxp c1 cseq cfv cN
    c1 caddc co cz cA csn cxp cfv cF co wceq gd-pow-step.n cF cz cA csn cxp cN
    gd-fold-step ax-mp eqtri cN c1 caddc co cz cA csn cxp cfv cA cN cF cz cA
    csn cxp c1 cseq cfv cF cN c1 caddc co cz wcel cN c1 caddc co cz cA csn cxp
    cfv cA wceq cN cz wcel c1 cz wcel wa cN c1 caddc co cz wcel cN cz wcel c1
    cz wcel cN c1 cuz cfv wcel cN cz wcel gd-pow-step.n c1 cN eluzelz ax-mp 1z
    pm3.2i cN c1 zaddcl ax-mp cz cA cN c1 caddc co cA cB gd-pow-step.a elexi
    fvconst2 ax-mp oveq2i eqtri cN cF cz cA csn cxp c1 cseq cfv cA cF cN
    cgd-pow cA cF cA cF cN cgd-pow cN cF cz cA csn cxp c1 cseq cfv cA cF cN
    df-gd-pow eqcomi oveq1i eqtri
  $.
$}
${
  $d x k $.
  $d x A $.
  $d x B $.
  $d x F $.
  $d x M $.
  $d x N $.
  $d k A $.
  $d k B $.
  $d k F $.
  $d k M $.
  $d k N $.
  gd-pow-add.law $e |- GodLaw ( F , B ) $.
  gd-pow-add.assoc $e |- GodAssoc ( F , B ) $.
  gd-pow-add.a $e |- A e. B $.
  gd-pow-add.p $e |- M e. ( ZZ>= ` 1 ) $.
  gd-pow-add.q $e |- N e. ( ZZ>= ` 1 ) $.
  $( GOD1TEXT:4731:4817 $)
  gd-pow-add $p |- ( GodPow ( A , F , M ) F GodPow ( A , F , N ) ) = GodPow (
    A , F , ( M + N ) ) $=
    cA cF cM cgd-pow cA cF cN cgd-pow cF co cM cN caddc co cF cz cA csn cxp c1
    cseq cfv cA cF cM cN caddc co cgd-pow cA cF cM cgd-pow cA cF cN cgd-pow cF
    co cN cM caddc co cF cz cA csn cxp c1 cseq cfv cM cN caddc co cF cz cA csn
    cxp c1 cseq cfv cA cF cM cgd-pow cA cF cN cgd-pow cF co cM cF cz cA csn
    cxp c1 cseq cfv cN cM caddc co cF cz cA csn cxp cM c1 caddc co cseq cfv cF
    co cN cM caddc co cF cz cA csn cxp c1 cseq cfv cA cF cM cgd-pow cA cF cN
    cgd-pow cF co cM cF cz cA csn cxp c1 cseq cfv cA cF cN cgd-pow cF co cM cF
    cz cA csn cxp c1 cseq cfv cN cM caddc co cF cz cA csn cxp cM c1 caddc co
    cseq cfv cF co cA cF cM cgd-pow cM cF cz cA csn cxp c1 cseq cfv cA cF cN
    cgd-pow cF cA cF cM df-gd-pow oveq1i cA cF cN cgd-pow cN cM caddc co cF cz
    cA csn cxp cM c1 caddc co cseq cfv cM cF cz cA csn cxp c1 cseq cfv cF cA
    cF cN cgd-pow cN cM caddc co cF cz cA csn cxp c1 cM caddc co cseq cfv cN
    cM caddc co cF cz cA csn cxp cM c1 caddc co cseq cfv cA cF cN cgd-pow cN
    cF cz cA csn cxp c1 cseq cfv cN cM caddc co cF cz cA csn cxp c1 cM caddc
    co cseq cfv cA cF cN df-gd-pow wtru cN cF cz cA csn cxp c1 cseq cfv cN cM
    caddc co cF cz cA csn cxp c1 cM caddc co cseq cfv wceq tru wtru cF vk cz
    cA csn cxp cz cA csn cxp cM c1 cN cN c1 cuz cfv wcel wtru gd-pow-add.q a1i
    cM cz wcel wtru cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1 cM eluzelz
    ax-mp a1i vk cv c1 cN cfz co wcel vk cv cz cA csn cxp cfv vk cv cM caddc
    co cz cA csn cxp cfv wceq wtru vk cv c1 cN cfz co wcel vk cv cz cA csn cxp
    cfv cA vk cv cM caddc co cz cA csn cxp cfv vk cv c1 cN cfz co wcel vk cv
    cz wcel vk cv cz cA csn cxp cfv cA wceq c1 cN cfz co cz vk cv c1 cN fzssz
    sseli cz cA vk cv cA cB gd-pow-add.a elexi fvconst2 syl vk cv c1 cN cfz co
    wcel vk cv cM caddc co cz wcel vk cv cM caddc co cz cA csn cxp cfv cA wceq
    vk cv c1 cN cfz co wcel vk cv cz wcel cM cz wcel vk cv cM caddc co cz wcel
    c1 cN cfz co cz vk cv c1 cN fzssz sseli cM cz wcel vk cv c1 cN cfz co wcel
    cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1 cM eluzelz ax-mp a1i vk cv
    cM zaddcl syl2anc cz cA vk cv cM caddc co cA cB gd-pow-add.a elexi
    fvconst2 syl eqtr4d adantl seqshft2 ax-mp eqtri cN cM caddc co cF cz cA
    csn cxp c1 cM caddc co cseq cF cz cA csn cxp cM c1 caddc co cseq c1 cM
    caddc co cM c1 caddc co wceq cF cz cA csn cxp c1 cM caddc co cseq cF cz cA
    csn cxp cM c1 caddc co cseq wceq c1 cM c1 cz wcel c1 cc wcel 1z c1 zcn
    ax-mp cM cz wcel cM cc wcel cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1
    cM eluzelz ax-mp cM zcn ax-mp addcomi cF cz cA csn cxp c1 cM caddc co cM
    c1 caddc co seqeq1 ax-mp fveq1i eqtri oveq2i eqtri cN cM caddc co cF cz cA
    csn cxp c1 cseq cfv cM cF cz cA csn cxp c1 cseq cfv cN cM caddc co cF cz
    cA csn cxp cM c1 caddc co cseq cfv cF co vx cB cF cz cA csn cxp cM cN cM
    caddc co gd-pow-add.law gd-pow-add.assoc gd-pow-add.p cN cM caddc co c1 cM
    caddc co cuz cfv wcel cN cM caddc co cM c1 caddc co cuz cfv wcel cN c1 cuz
    cfv wcel cN cM caddc co c1 cM caddc co cuz cfv wcel gd-pow-add.q cM c1 cN
    cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1 cM eluzelz ax-mp eluzaddi
    ax-mp c1 cM caddc co cuz cfv cM c1 caddc co cuz cfv cN cM caddc co c1 cM
    caddc co cM c1 caddc co cuz c1 cM c1 cz wcel c1 cc wcel 1z c1 zcn ax-mp cM
    cz wcel cM cc wcel cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1 cM
    eluzelz ax-mp cM zcn ax-mp addcomi fveq2i eleq2i mpbi vx cv cz cA csn cxp
    cfv cB wcel vx c1 cN cM caddc co cfz co vx cv c1 cN cM caddc co cfz co
    wcel vx cv cz cA csn cxp cfv cA cB vx cv c1 cN cM caddc co cfz co wcel vx
    cv cz wcel vx cv cz cA csn cxp cfv cA wceq c1 cN cM caddc co cfz co cz vx
    cv c1 cN cM caddc co fzssz sseli cz cA vx cv cA cB gd-pow-add.a elexi
    fvconst2 syl cA cB wcel vx cv c1 cN cM caddc co cfz co wcel gd-pow-add.a
    a1i eqeltrd rgen gd-fold-split eqcomi eqtri cN cM caddc co cM cN caddc co
    cF cz cA csn cxp c1 cseq cN cM cN cz wcel cN cc wcel cN c1 cuz cfv wcel cN
    cz wcel gd-pow-add.q c1 cN eluzelz ax-mp cN zcn ax-mp cM cz wcel cM cc
    wcel cM c1 cuz cfv wcel cM cz wcel gd-pow-add.p c1 cM eluzelz ax-mp cM zcn
    ax-mp addcomi fveq2i eqtri cA cF cM cN caddc co cgd-pow cM cN caddc co cF
    cz cA csn cxp c1 cseq cfv cA cF cM cN caddc co df-gd-pow eqcomi eqtri
  $.
$}
${
  gd-comm-left-solution.law $e |- GodLaw ( F , B ) $.
  gd-comm-left-solution.assoc $e |- GodAssoc ( F , B ) $.
  gd-comm-left-solution.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-comm-left-solution.a $e |- A e. B $.
  gd-comm-left-solution.b $e |- C e. B $.
  gd-comm-left-solution.x $e |- X e. B $.
  gd-comm-left-solution.inv $e |- GodInv ( U , A , E , F , B ) $.
  gd-comm-left-solution.comm $e |- GodComm ( F , B ) $.
  $( GOD1TEXT:17625:17958 $)
  gd-comm-left-solution $p |- ( ( A F X ) = C <-> X = ( C F U ) ) $=
    cA cX cF co cC wceq cX cU cC cF co wceq cX cC cU cF co wceq cA cB cC cU cE
    cF cX gd-comm-left-solution.law gd-comm-left-solution.assoc
    gd-comm-left-solution.neutral gd-comm-left-solution.a
    gd-comm-left-solution.b gd-comm-left-solution.x gd-comm-left-solution.inv
    gd-left-solution cU cC cF co cC cU cF co cX cB cF cU cC
    gd-comm-left-solution.comm cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-comm-left-solution.inv cA cB
    cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-comm-left-solution.b gd-comm-value eqeq2i bitri
  $.
$}
${
  gd-comm-solution-witness.law $e |- GodLaw ( F , B ) $.
  gd-comm-solution-witness.assoc $e |- GodAssoc ( F , B ) $.
  gd-comm-solution-witness.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-comm-solution-witness.a $e |- A e. B $.
  gd-comm-solution-witness.b $e |- C e. B $.
  gd-comm-solution-witness.inv $e |- GodInv ( U , A , E , F , B ) $.
  gd-comm-solution-witness.comm $e |- GodComm ( F , B ) $.
  $( GOD1TEXT:17625:17958 $)
  gd-comm-solution-witness $p |- ( ( C F U ) e. B /\ ( A F ( C F U ) ) = C )
    $=
    cC cU cF co cB wcel cA cC cU cF co cF co cC wceq cC cB cU cF
    gd-comm-solution-witness.law gd-comm-solution-witness.b cU cB wcel cU cA
    cF co cE wceq cA cB cU cE cF wgd-leftinv cU cB wcel cU cA cF co cE wceq wa
    cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv cA cB cU cE cF
    wgd-inv cA cB cU cE cF wgd-leftinv cA cB cU cE cF wgd-rightinv wa
    gd-comm-solution-witness.inv cA cB cU cE cF df-gd-inv mpbi simpli cA cB cU
    cE cF df-gd-leftinv mpbi simpli gd-lawcl cA cC cU cF co cF co cC wceq cC
    cU cF co cC cU cF co wceq cC cU cF co eqid cA cB cC cU cE cF cC cU cF co
    gd-comm-solution-witness.law gd-comm-solution-witness.assoc
    gd-comm-solution-witness.neutral gd-comm-solution-witness.a
    gd-comm-solution-witness.b cC cB cU cF gd-comm-solution-witness.law
    gd-comm-solution-witness.b cU cB wcel cU cA cF co cE wceq cA cB cU cE cF
    wgd-leftinv cU cB wcel cU cA cF co cE wceq wa cA cB cU cE cF wgd-leftinv
    cA cB cU cE cF wgd-rightinv cA cB cU cE cF wgd-inv cA cB cU cE cF
    wgd-leftinv cA cB cU cE cF wgd-rightinv wa gd-comm-solution-witness.inv cA
    cB cU cE cF df-gd-inv mpbi simpli cA cB cU cE cF df-gd-leftinv mpbi simpli
    gd-lawcl gd-comm-solution-witness.inv gd-comm-solution-witness.comm
    gd-comm-left-solution mpbir pm3.2i
  $.
$}
${
  $d x y $.
  $d x y B $.
  $d x y F $.
  $d x y X $.
  $d x y Y $.
  gd-comm-imp.comm $e |- GodComm ( F , B ) $.
  $( GOD1TEXT:5324:5527 $)
  gd-comm-imp $p |- ( ( X e. B /\ Y e. B ) -> ( X F Y ) = ( Y F X ) ) $=
    cX cB wcel cY cB wcel wa vx cv vy cv cF co vy cv vx cv cF co wceq vy cB
    wral vx cB wral cX cY cF co cY cX cF co wceq vx cv vy cv cF co vy cv vx cv
    cF co wceq vy cB wral vx cB wral cX cB wcel cY cB wcel wa cB cF wgd-comm
    vx cv vy cv cF co vy cv vx cv cF co wceq vy cB wral vx cB wral
    gd-comm-imp.comm vx vy cB cF df-gd-comm mpbi a1i vx cv vy cv cF co vy cv
    vx cv cF co wceq cX cY cF co cY cX cF co wceq cX vy cv cF co vy cv cX cF
    co wceq vx vy cX cY cB cB vx cv cX wceq vx cv vy cv cF co cX vy cv cF co
    vy cv vx cv cF co vy cv cX cF co vx cv cX wceq vx cv cX vy cv vy cv cF vx
    cv cX wceq id vx cv cX wceq vy cv eqidd oveq12d vx cv cX wceq vy cv vy cv
    vx cv cX cF vx cv cX wceq vy cv eqidd vx cv cX wceq id oveq12d eqeq12d vy
    cv cY wceq cX vy cv cF co cX cY cF co vy cv cX cF co cY cX cF co vy cv cY
    wceq cX cX vy cv cY cF vy cv cY wceq cX eqidd vy cv cY wceq id oveq12d vy
    cv cY wceq vy cv cY cX cX cF vy cv cY wceq id vy cv cY wceq cX eqidd
    oveq12d eqeq12d rspc2v mpd
  $.
$}
${
  $d x y z k $.
  $d x y z k B $.
  $d x y z k F $.
  $d x y z k G $.
  $d x y z k R $.
  $d x y z k N $.
  $d k H $.
  gd-fold-reorder.law $e |- GodLaw ( F , B ) $.
  gd-fold-reorder.assoc $e |- GodAssoc ( F , B ) $.
  gd-fold-reorder.comm $e |- GodComm ( F , B ) $.
  gd-fold-reorder.n $e |- N e. ( ZZ>= ` 1 ) $.
  gd-fold-reorder.perm $e |- R : ( 1 ... N ) -1-1-onto-> ( 1 ... N ) $.
  gd-fold-reorder.family $e |- A. x e. ( 1 ... N ) ( G ` x ) e. B $.
  gd-fold-reorder.reindexed $e |- A. k e. ( 1 ... N ) ( H ` k ) = ( G ` ( R ` k ) ) $.
  $( GOD1TEXT:5730:6416 $)
  gd-fold-reorder $p |- ( seq 1 ( F , H ) ` N ) = ( seq 1 ( F , G ) ` N ) $=
    wtru cN cF cH c1 cseq cfv cN cF cG c1 cseq cfv wceq tru wtru vx vy vz cB
    cF cB vk cR cG cH c1 cN vx cv cB wcel vy cv cB wcel wa vx cv vy cv cF co
    cB wcel wtru vx cv vy cv cB cB cB cF cB cvv wcel cB cB cxp cB cF wf cB cF
    wgd-law cB cvv wcel cB cB cxp cB cF wf wa gd-fold-reorder.law cB cF
    df-gd-law mpbi simpri fovcl adantl vx cv cB wcel vy cv cB wcel wa vx cv vy
    cv cF co vy cv vx cv cF co wceq wtru cB cF vx cv vy cv
    gd-fold-reorder.comm gd-comm-imp adantl vx cv cB wcel vy cv cB wcel vz cv
    cB wcel w3a vx cv vy cv cF co vz cv cF co vx cv vy cv vz cv cF co cF co
    wceq wtru vx cv cB wcel vy cv cB wcel vz cv cB wcel w3a vx cv vy cv vz cv
    cF co cF co vx cv vy cv cF co vz cv cF co cB cF vx cv vy cv vz cv
    gd-fold-reorder.assoc gd-assoc-imp eqcomd adantl cN c1 cuz cfv wcel wtru
    gd-fold-reorder.n a1i cB cB wss wtru cB ssid a1i c1 cN cfz co c1 cN cfz co
    cR wf1o wtru gd-fold-reorder.perm a1i vx cv c1 cN cfz co wcel vx cv cG cfv
    cB wcel wtru vx cv cG cfv cB wcel vx c1 cN cfz co wral vx cv c1 cN cfz co
    wcel vx cv cG cfv cB wcel wi gd-fold-reorder.family vx cv cG cfv cB wcel
    vx c1 cN cfz co rsp ax-mp adantl vk cv c1 cN cfz co wcel vk cv cH cfv vk
    cv cR cfv cG cfv wceq wtru vk cv cH cfv vk cv cR cfv cG cfv wceq vk c1 cN
    cfz co wral vk cv c1 cN cfz co wcel vk cv cH cfv vk cv cR cfv cG cfv wceq
    wi gd-fold-reorder.reindexed vk cv cH cfv vk cv cR cfv cG cfv wceq vk c1
    cN cfz co rsp ax-mp adantl seqf1o ax-mp
  $.
$}
${
  $d x k $.
  $d x k F $.
  $d x k B $.
  $d x k G $.
  $d x k I $.
  $d x k J $.
  $d x k K $.
  $d x k N $.
  gd-fold-enumeration.law $e |- GodLaw ( F , B ) $.
  gd-fold-enumeration.assoc $e |- GodAssoc ( F , B ) $.
  gd-fold-enumeration.comm $e |- GodComm ( F , B ) $.
  gd-fold-enumeration.n $e |- N e. ( ZZ>= ` 1 ) $.
  gd-fold-enumeration.f $e |- G : I --> B $.
  gd-fold-enumeration.j $e |- J : ( 1 ... N ) -1-1-onto-> I $.
  gd-fold-enumeration.k $e |- K : ( 1 ... N ) -1-1-onto-> I $.
  $( GOD1TEXT:5730:6416 $)
  gd-fold-enumeration $p |- ( seq 1 ( F , ( G o. K ) ) ` N ) = ( seq 1 ( F , (
    G o. J ) ) ` N ) $=
    vx cB cJ ccnv cK ccom vk cF cG cJ ccom cG cK ccom cN
    gd-fold-enumeration.law gd-fold-enumeration.assoc gd-fold-enumeration.comm
    gd-fold-enumeration.n cI c1 cN cfz co cJ ccnv wf1o c1 cN cfz co cI cK wf1o
    wa c1 cN cfz co c1 cN cfz co cJ ccnv cK ccom wf1o cI c1 cN cfz co cJ ccnv
    wf1o c1 cN cfz co cI cK wf1o c1 cN cfz co cI cJ wf1o cI c1 cN cfz co cJ
    ccnv wf1o gd-fold-enumeration.j c1 cN cfz co cI cJ f1ocnv ax-mp
    gd-fold-enumeration.k pm3.2i c1 cN cfz co cI c1 cN cfz co cJ ccnv cK f1oco
    ax-mp vx cv cG cJ ccom cfv cB wcel vx c1 cN cfz co c1 cN cfz co cB cG cJ
    ccom wf vx cv c1 cN cfz co wcel vx cv cG cJ ccom cfv cB wcel cI cB cG wf
    c1 cN cfz co cI cJ wf wa c1 cN cfz co cB cG cJ ccom wf cI cB cG wf c1 cN
    cfz co cI cJ wf gd-fold-enumeration.f c1 cN cfz co cI cJ wf1o c1 cN cfz co
    cI cJ wf gd-fold-enumeration.j c1 cN cfz co cI cJ f1of ax-mp pm3.2i c1 cN
    cfz co cI cB cG cJ fco ax-mp c1 cN cfz co cB vx cv cG cJ ccom ffvelcdm
    mpan rgen vk cv cG cK ccom cfv vk cv cJ ccnv cK ccom cfv cG cJ ccom cfv
    wceq vk c1 cN cfz co vk cv c1 cN cfz co wcel vk cv cG cK ccom cfv vk cv cG
    cJ ccom cJ ccnv cK ccom ccom cfv vk cv cJ ccnv cK ccom cfv cG cJ ccom cfv
    vk cv cG cJ ccom cJ ccnv cK ccom ccom cfv vk cv cG cK ccom cfv vk cv cG cJ
    ccom cJ ccnv cK ccom ccom cG cK ccom cG cJ ccom cJ ccnv cK ccom ccom cG cJ
    cJ ccnv cK ccom ccom ccom cG cK ccom cG cJ cJ ccnv cK ccom coass cJ cJ
    ccnv cK ccom ccom cK cG cJ cJ ccnv cK ccom ccom cid cI cres cK ccom cK cJ
    cJ ccnv cK ccom ccom cJ cJ ccnv ccom cK ccom cid cI cres cK ccom cJ cJ
    ccnv ccom cK ccom cJ cJ ccnv cK ccom ccom cJ cJ ccnv cK coass eqcomi cJ cJ
    ccnv ccom cid cI cres cK c1 cN cfz co cI cJ wf1o cJ cJ ccnv ccom cid cI
    cres wceq gd-fold-enumeration.j c1 cN cfz co cI cJ f1ococnv2 ax-mp coeq1i
    eqtri c1 cN cfz co cI cK wf cid cI cres cK ccom cK wceq c1 cN cfz co cI cK
    wf1o c1 cN cfz co cI cK wf gd-fold-enumeration.k c1 cN cfz co cI cK f1of
    ax-mp c1 cN cfz co cI cK fcoi2 ax-mp eqtri coeq2i eqtri fveq1i eqcomi c1
    cN cfz co c1 cN cfz co cJ ccnv cK ccom wf vk cv c1 cN cfz co wcel vk cv cG
    cJ ccom cJ ccnv cK ccom ccom cfv vk cv cJ ccnv cK ccom cfv cG cJ ccom cfv
    wceq c1 cN cfz co c1 cN cfz co cJ ccnv cK ccom wf1o c1 cN cfz co c1 cN cfz
    co cJ ccnv cK ccom wf cI c1 cN cfz co cJ ccnv wf1o c1 cN cfz co cI cK wf1o
    wa c1 cN cfz co c1 cN cfz co cJ ccnv cK ccom wf1o cI c1 cN cfz co cJ ccnv
    wf1o c1 cN cfz co cI cK wf1o c1 cN cfz co cI cJ wf1o cI c1 cN cfz co cJ
    ccnv wf1o gd-fold-enumeration.j c1 cN cfz co cI cJ f1ocnv ax-mp
    gd-fold-enumeration.k pm3.2i c1 cN cfz co cI c1 cN cfz co cJ ccnv cK f1oco
    ax-mp c1 cN cfz co c1 cN cfz co cJ ccnv cK ccom f1of ax-mp c1 cN cfz co c1
    cN cfz co vk cv cG cJ ccom cJ ccnv cK ccom fvco3 mpan eqtrid rgen
    gd-fold-reorder
  $.
$}
${
  $d x y $.
  $d x y B $.
  $d x y F $.
  $d x y G $.
  $d x y N $.
  gd-fold-closure.law $e |- GodLaw ( F , B ) $.
  gd-fold-closure.n $e |- N e. ( ZZ>= ` 1 ) $.
  gd-fold-closure.family $e |- A. x e. ( 1 ... N ) ( G ` x ) e. B $.
  $( GOD1TEXT:5730:6416 $)
  gd-fold-closure $p |- ( seq 1 ( F , G ) ` N ) e. B $=
    wtru cN cF cG c1 cseq cfv cB wcel tru wtru vx vy cF cB cG c1 cN cN c1 cuz
    cfv wcel wtru gd-fold-closure.n a1i vx cv c1 cN cfz co wcel vx cv cG cfv
    cB wcel wtru vx cv cG cfv cB wcel vx c1 cN cfz co wral vx cv c1 cN cfz co
    wcel vx cv cG cfv cB wcel wi gd-fold-closure.family vx cv cG cfv cB wcel
    vx c1 cN cfz co rsp ax-mp adantl vx cv cB wcel vy cv cB wcel wa vx cv vy
    cv cF co cB wcel wtru vx cv vy cv cB cB cB cF cB cvv wcel cB cB cxp cB cF
    wf cB cF wgd-law cB cvv wcel cB cB cxp cB cF wf wa gd-fold-closure.law cB
    cF df-gd-law mpbi simpri fovcl adantl seqcl ax-mp
  $.
$}

${
  $( GOD1TEXT:6974:7699. Group the first row. $)
  gd-fold-rows-base.row $e |- ( H ` 1 ) = ( seq 1 ( F , G ) ` M ) $.
  gd-fold-rows-base $p |- ( seq 1 ( F , G ) ` M ) = ( seq 1 ( F , H ) ` 1 ) $=
    c1 cF cH c1 cseq cfv cM cF cG c1 cseq cfv c1 cF cH c1 cseq cfv c1 cH cfv
    cM cF cG c1 cseq cfv cF cH gd-fold-start gd-fold-rows-base.row eqtri
    eqcomi
  $.
$}

${
  $( GOD1TEXT:7845:8217 $)
  $d A x y z $.
  $d B y z $.
  $d C x z $.
  $d x y $.
  gd-fold-bound-rename.rename $e |- ( x = y -> B = C ) $.
  gd-fold-bound-rename $p |- ( seq M ( F , ( x e. A |-> B ) ) ` N ) = ( seq M
    ( F , ( y e. A |-> C ) ) ` N ) $=
    cN cF vx cA cB cmpt cM cseq cF vy cA cC cmpt cM cseq vx cA cB cmpt vy cA
    cC cmpt wceq cF vx cA cB cmpt cM cseq cF vy cA cC cmpt cM cseq wceq vx vy
    cA cB cC gd-fold-bound-rename.rename cbvmptv cF vx cA cB cmpt vy cA cC
    cmpt cM seqeq3 ax-mp fveq1i
  $.
$}

${
  $( GOD1TEXT:6974:7699. Group the next row under a common induction hypothesis. $)
  $d x y z $.
  $d x y z B $.
  $d x y z F $.
  $d x y z G $.
  $d x y z M $.
  $d x y z N $.
  $d x y z ph $.
  gd-fold-rows-stepd.law $e |- GodLaw ( F , B ) $.
  gd-fold-rows-stepd.assoc $e |- GodAssoc ( F , B ) $.
  gd-fold-rows-stepd.prefix $e |- ( ph -> M e. ( ZZ>= ` 1 ) ) $.
  gd-fold-rows-stepd.suffix $e |- ( ph -> N e. ( ZZ>= ` ( M + 1 ) ) ) $.
  gd-fold-rows-stepd.k $e |- ( ph -> K e. ( ZZ>= ` 1 ) ) $.
  gd-fold-rows-stepd.family $e |- ( ( ph /\ x e. ( 1 ... N ) ) -> ( G ` x ) e. B ) $.
  gd-fold-rows-stepd.ih $e |- ( ph -> ( seq 1 ( F , G ) ` M ) = ( seq 1 ( F , H ) ` K ) ) $.
  gd-fold-rows-stepd.row $e |- ( ph -> ( H ` ( K + 1 ) ) = ( seq ( M + 1 ) ( F , G ) ` N ) ) $.
  gd-fold-rows-stepd $p |- ( ph -> ( seq 1 ( F , G ) ` N ) = ( seq 1 ( F , H )
    ` ( K + 1 ) ) ) $=
    wph cN cF cG c1 cseq cfv cK cF cH c1 cseq cfv cK c1 caddc co cH cfv cF co
    cK c1 caddc co cF cH c1 cseq cfv wph cN cF cG c1 cseq cfv cM cF cG c1 cseq
    cfv cN cF cG cM c1 caddc co cseq cfv cF co cK cF cH c1 cseq cfv cN cF cG
    cM c1 caddc co cseq cfv cF co cK cF cH c1 cseq cfv cK c1 caddc co cH cfv
    cF co wph vx vy vz cF cB cG c1 cM cN vx cv cB wcel vy cv cB wcel wa vx cv
    vy cv cF co cB wcel wph vx cv vy cv cB cB cB cF cB cvv wcel cB cB cxp cB
    cF wf cB cF wgd-law cB cvv wcel cB cB cxp cB cF wf wa
    gd-fold-rows-stepd.law cB cF df-gd-law mpbi simpri fovcl adantl vx cv cB
    wcel vy cv cB wcel vz cv cB wcel w3a vx cv vy cv cF co vz cv cF co vx cv
    vy cv vz cv cF co cF co wceq wph vx cv cB wcel vy cv cB wcel vz cv cB wcel
    w3a vx cv vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co cB cF vx
    cv vy cv vz cv gd-fold-rows-stepd.assoc gd-assoc-imp eqcomd adantl
    gd-fold-rows-stepd.suffix gd-fold-rows-stepd.prefix
    gd-fold-rows-stepd.family seqsplit wph cM cF cG c1 cseq cfv cK cF cH c1
    cseq cfv cN cF cG cM c1 caddc co cseq cfv cF gd-fold-rows-stepd.ih oveq1d
    wph cN cF cG cM c1 caddc co cseq cfv cK c1 caddc co cH cfv cK cF cH c1
    cseq cfv cF wph cK c1 caddc co cH cfv cN cF cG cM c1 caddc co cseq cfv
    gd-fold-rows-stepd.row eqcomd oveq2d 3eqtrd wph cK c1 cuz cfv wcel cK c1
    caddc co cF cH c1 cseq cfv cK cF cH c1 cseq cfv cK c1 caddc co cH cfv cF
    co wceq gd-fold-rows-stepd.k cF cH cK gd-fold-step syl eqtr4d
  $.
$}

${
  $( GOD1TEXT:6974:7699. Induction over the finite interval of row indices. $)
  $d x y j $.
  $d x y j B $.
  $d x y j F $.
  $d x y j G $.
  $d x y j H $.
  $d x y j N $.
  $d x y j T $.
  gd-fold-group-rows.law $e |- GodLaw ( F , B ) $.
  gd-fold-group-rows.assoc $e |- GodAssoc ( F , B ) $.
  gd-fold-group-rows.n $e |- N e. ( ZZ>= ` 1 ) $.
  gd-fold-group-rows.first $e |- ( H ` 1 ) = ( seq 1 ( F , G ) ` ( T ` 1 ) ) $.
  gd-fold-group-rows.cuts $e |- A. y e. ( 1 ..^ N ) ( T ` y ) e. ( ZZ>= ` 1 ) $.
  gd-fold-group-rows.next $e |- A. y e. ( 1 ..^ N ) ( T ` ( y + 1 ) ) e. ( ZZ>= ` ( ( T ` y ) + 1 ) ) $.
  gd-fold-group-rows.cells $e |- A. y e. ( 1 ..^ N ) A. x e. ( 1 ... ( T ` ( y + 1 ) ) ) ( G ` x ) e. B $.
  gd-fold-group-rows.row $e |- A. y e. ( 1 ..^ N ) ( H ` ( y + 1 ) ) = ( seq ( ( T ` y ) + 1 ) ( F , G ) ` ( T ` ( y + 1 ) ) ) $.
  gd-fold-group-rows $p |- ( seq 1 ( F , G ) ` ( T ` N ) ) = ( seq 1 ( F , H )
    ` N ) $=
    cN c1 cN cfz co wcel cN cT cfv cF cG c1 cseq cfv cN cF cH c1 cseq cfv wceq
    cN c1 cuz cfv wcel cN c1 cN cfz co wcel gd-fold-group-rows.n c1 cN eluzfz2
    ax-mp vj cv cT cfv cF cG c1 cseq cfv vj cv cF cH c1 cseq cfv wceq c1 cT
    cfv cF cG c1 cseq cfv c1 cF cH c1 cseq cfv wceq vy cv cT cfv cF cG c1 cseq
    cfv vy cv cF cH c1 cseq cfv wceq vy cv c1 caddc co cT cfv cF cG c1 cseq
    cfv vy cv c1 caddc co cF cH c1 cseq cfv wceq cN cT cfv cF cG c1 cseq cfv
    cN cF cH c1 cseq cfv wceq vj vy cN c1 cN vj cv c1 wceq vj cv cT cfv cF cG
    c1 cseq cfv c1 cT cfv cF cG c1 cseq cfv vj cv cF cH c1 cseq cfv c1 cF cH
    c1 cseq cfv vj cv c1 wceq vj cv cT cfv c1 cT cfv cF cG c1 cseq vj cv c1
    wceq vj cv c1 cT vj cv c1 wceq id fveq2d fveq2d vj cv c1 wceq vj cv c1 cF
    cH c1 cseq vj cv c1 wceq id fveq2d eqeq12d vj cv vy cv wceq vj cv cT cfv
    cF cG c1 cseq cfv vy cv cT cfv cF cG c1 cseq cfv vj cv cF cH c1 cseq cfv
    vy cv cF cH c1 cseq cfv vj cv vy cv wceq vj cv cT cfv vy cv cT cfv cF cG
    c1 cseq vj cv vy cv wceq vj cv vy cv cT vj cv vy cv wceq id fveq2d fveq2d
    vj cv vy cv wceq vj cv vy cv cF cH c1 cseq vj cv vy cv wceq id fveq2d
    eqeq12d vj cv vy cv c1 caddc co wceq vj cv cT cfv cF cG c1 cseq cfv vy cv
    c1 caddc co cT cfv cF cG c1 cseq cfv vj cv cF cH c1 cseq cfv vy cv c1
    caddc co cF cH c1 cseq cfv vj cv vy cv c1 caddc co wceq vj cv cT cfv vy cv
    c1 caddc co cT cfv cF cG c1 cseq vj cv vy cv c1 caddc co wceq vj cv vy cv
    c1 caddc co cT vj cv vy cv c1 caddc co wceq id fveq2d fveq2d vj cv vy cv
    c1 caddc co wceq vj cv vy cv c1 caddc co cF cH c1 cseq vj cv vy cv c1
    caddc co wceq id fveq2d eqeq12d vj cv cN wceq vj cv cT cfv cF cG c1 cseq
    cfv cN cT cfv cF cG c1 cseq cfv vj cv cF cH c1 cseq cfv cN cF cH c1 cseq
    cfv vj cv cN wceq vj cv cT cfv cN cT cfv cF cG c1 cseq vj cv cN wceq vj cv
    cN cT vj cv cN wceq id fveq2d fveq2d vj cv cN wceq vj cv cN cF cH c1 cseq
    vj cv cN wceq id fveq2d eqeq12d c1 cT cfv cF cG c1 cseq cfv c1 cF cH c1
    cseq cfv wceq cN c1 cuz cfv wcel cF cG cH c1 cT cfv
    gd-fold-group-rows.first gd-fold-rows-base a1i vy cv c1 cN cfzo co wcel vy
    cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq vy cv c1 caddc co
    cT cfv cF cG c1 cseq cfv vy cv c1 caddc co cF cH c1 cseq cfv wceq vy cv c1
    cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv
    wceq wa vx cB cF cG cH vy cv vy cv cT cfv vy cv c1 caddc co cT cfv
    gd-fold-group-rows.law gd-fold-group-rows.assoc vy cv c1 cN cfzo co wcel
    vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vy cv c1 cN
    cfzo co wcel vy cv cT cfv c1 cuz cfv wcel vy cv c1 cN cfzo co wcel vy cv
    cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq simpl vy cv cT cfv
    c1 cuz cfv wcel vy c1 cN cfzo co wral vy cv c1 cN cfzo co wcel vy cv cT
    cfv c1 cuz cfv wcel wi gd-fold-group-rows.cuts vy cv cT cfv c1 cuz cfv
    wcel vy c1 cN cfzo co rsp ax-mp syl vy cv c1 cN cfzo co wcel vy cv cT cfv
    cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vy cv c1 cN cfzo co wcel
    vy cv c1 caddc co cT cfv vy cv cT cfv c1 caddc co cuz cfv wcel vy cv c1 cN
    cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq
    simpl vy cv c1 caddc co cT cfv vy cv cT cfv c1 caddc co cuz cfv wcel vy c1
    cN cfzo co wral vy cv c1 cN cfzo co wcel vy cv c1 caddc co cT cfv vy cv cT
    cfv c1 caddc co cuz cfv wcel wi gd-fold-group-rows.next vy cv c1 caddc co
    cT cfv vy cv cT cfv c1 caddc co cuz cfv wcel vy c1 cN cfzo co rsp ax-mp
    syl vy cv c1 cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1
    cseq cfv wceq wa vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv c1
    cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv
    wceq simpl vy cv c1 cN elfzouz syl vy cv c1 cN cfzo co wcel vy cv cT cfv
    cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vx cv c1 vy cv c1 caddc
    co cT cfv cfz co wcel vx cv cG cfv cB wcel vy cv c1 cN cfzo co wcel vy cv
    cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vx cv cG cfv cB
    wcel vx c1 vy cv c1 caddc co cT cfv cfz co wral vx cv c1 vy cv c1 caddc co
    cT cfv cfz co wcel vx cv cG cfv cB wcel wi vy cv c1 cN cfzo co wcel vy cv
    cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vy cv c1 cN cfzo
    co wcel vx cv cG cfv cB wcel vx c1 vy cv c1 caddc co cT cfv cfz co wral vy
    cv c1 cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy cv cF cH c1 cseq
    cfv wceq simpl vx cv cG cfv cB wcel vx c1 vy cv c1 caddc co cT cfv cfz co
    wral vy c1 cN cfzo co wral vy cv c1 cN cfzo co wcel vx cv cG cfv cB wcel
    vx c1 vy cv c1 caddc co cT cfv cfz co wral wi gd-fold-group-rows.cells vx
    cv cG cfv cB wcel vx c1 vy cv c1 caddc co cT cfv cfz co wral vy c1 cN cfzo
    co rsp ax-mp syl vx cv cG cfv cB wcel vx c1 vy cv c1 caddc co cT cfv cfz
    co rsp syl imp vy cv c1 cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv vy
    cv cF cH c1 cseq cfv wceq simpr vy cv c1 cN cfzo co wcel vy cv cT cfv cF
    cG c1 cseq cfv vy cv cF cH c1 cseq cfv wceq wa vy cv c1 cN cfzo co wcel vy
    cv c1 caddc co cH cfv vy cv c1 caddc co cT cfv cF cG vy cv cT cfv c1 caddc
    co cseq cfv wceq vy cv c1 cN cfzo co wcel vy cv cT cfv cF cG c1 cseq cfv
    vy cv cF cH c1 cseq cfv wceq simpl vy cv c1 caddc co cH cfv vy cv c1 caddc
    co cT cfv cF cG vy cv cT cfv c1 caddc co cseq cfv wceq vy c1 cN cfzo co
    wral vy cv c1 cN cfzo co wcel vy cv c1 caddc co cH cfv vy cv c1 caddc co
    cT cfv cF cG vy cv cT cfv c1 caddc co cseq cfv wceq wi
    gd-fold-group-rows.row vy cv c1 caddc co cH cfv vy cv c1 caddc co cT cfv
    cF cG vy cv cT cfv c1 caddc co cseq cfv wceq vy c1 cN cfzo co rsp ax-mp
    syl gd-fold-rows-stepd ex fzind2 ax-mp
  $.
$}

${
  $( GOD1TEXT:8218:8497. Pointwise neutral law. $)
  $d x A $.
  $d x B $.
  $d x E $.
  $d x F $.
  gd-neutral-left-imp.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-neutral-left-imp $p |- ( A e. B -> ( E F A ) = A ) $=
    cA cB wcel cE vx cv cF co vx cv wceq vx cB wral cE cA cF co cA wceq cE vx
    cv cF co vx cv wceq vx cB wral cA cB wcel cE vx cv cF co vx cv wceq vx cv
    cE cF co vx cv wceq wa vx cB wral cE vx cv cF co vx cv wceq vx cB wral cE
    cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co vx cv wceq wa vx cB wral
    cB cE cF wgd-neutral cE cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co
    vx cv wceq wa vx cB wral wa gd-neutral-left-imp.neutral vx cB cE cF
    df-gd-neutral mpbi simpri cE vx cv cF co vx cv wceq vx cv cE cF co vx cv
    wceq wa cE vx cv cF co vx cv wceq vx cB cE vx cv cF co vx cv wceq vx cv cE
    cF co vx cv wceq simpl ralimi ax-mp a1i cE vx cv cF co vx cv wceq cE cA cF
    co cA wceq vx cA cB vx cv cA wceq cE vx cv cF co cE cA cF co vx cv cA vx
    cv cA cE cF oveq2 vx cv cA wceq id eqeq12d rspcv mpd
  $.
$}
${
  $( GOD1TEXT:8218:8497. Pointwise neutral law. $)
  $d x A $.
  $d x B $.
  $d x E $.
  $d x F $.
  gd-neutral-right-imp.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-neutral-right-imp $p |- ( A e. B -> ( A F E ) = A ) $=
    cA cB wcel vx cv cE cF co vx cv wceq vx cB wral cA cE cF co cA wceq vx cv
    cE cF co vx cv wceq vx cB wral cA cB wcel cE vx cv cF co vx cv wceq vx cv
    cE cF co vx cv wceq wa vx cB wral vx cv cE cF co vx cv wceq vx cB wral cE
    cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co vx cv wceq wa vx cB wral
    cB cE cF wgd-neutral cE cB wcel cE vx cv cF co vx cv wceq vx cv cE cF co
    vx cv wceq wa vx cB wral wa gd-neutral-right-imp.neutral vx cB cE cF
    df-gd-neutral mpbi simpri cE vx cv cF co vx cv wceq vx cv cE cF co vx cv
    wceq wa vx cv cE cF co vx cv wceq vx cB cE vx cv cF co vx cv wceq vx cv cE
    cF co vx cv wceq simpr ralimi ax-mp a1i vx cv cE cF co vx cv wceq cA cE cF
    co cA wceq vx cA cB vx cv cA wceq vx cv cE cF co cA cE cF co vx cv cA vx
    cv cA cE cF oveq1 vx cv cA wceq id eqeq12d rspcv mpd
  $.
$}
${
  $( GOD1PRF:14355:15253. The equality chain with both reflections as an antecedent. $)
  gd-reflections-equal-imp.assoc $e |- GodAssoc ( F , B ) $.
  gd-reflections-equal-imp.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-reflections-equal-imp.a $e |- A e. B $.
  gd-reflections-equal-imp $p |- ( ( GodLeftInv ( L , A , E , F , B ) /\
    GodRightInv ( R , A , E , F , B ) ) -> R = L ) $=
    cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cR cL cE cF co
    cL cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cR cL cA cR
    cF co cF co cL cE cF co cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cR cL cA cF co cR cF co cL cA cR cF co cF co cA cB cL cE
    cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cR cE cR cF co cL cA cF co
    cR cF co cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cE cR
    cF co cR cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cR cB
    wcel cE cR cF co cR wceq cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cA cB cR cE cF wgd-rightinv cR cB wcel cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv simpr cA cB cR cE cF wgd-rightinv
    cR cB wcel cA cR cF co cE wceq cA cB cR cE cF df-gd-rightinv simplbi syl
    cR cB cE cF gd-reflections-equal-imp.neutral gd-neutral-left-imp syl
    eqcomd cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cL cA cF
    co cR cF co cE cR cF co cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cL cA cF co cE cR cF cA cB cL cE cF wgd-leftinv cA cB cR
    cE cF wgd-rightinv wa cA cB cL cE cF wgd-leftinv cL cA cF co cE wceq cA cB
    cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv simpl cA cB cL cE cF
    wgd-leftinv cL cB wcel cL cA cF co cE wceq cA cB cL cE cF df-gd-leftinv
    simprbi syl oveq1d eqcomd eqtrd cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cL cA cR cF co cF co cL cA cF co cR cF co cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv wa cL cB wcel cA cB wcel cR cB
    wcel w3a cL cA cR cF co cF co cL cA cF co cR cF co wceq cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv wa cL cB wcel cA cB wcel cR cB
    wcel cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cL cE
    cF wgd-leftinv cL cB wcel cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv simpl cA cB cL cE cF wgd-leftinv cL cB wcel cL cA cF co cE
    wceq cA cB cL cE cF df-gd-leftinv simplbi syl cA cB wcel cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv wa gd-reflections-equal-imp.a a1i
    cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cR cE cF
    wgd-rightinv cR cB wcel cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv simpr cA cB cR cE cF wgd-rightinv cR cB wcel cA cR cF co cE
    wceq cA cB cR cE cF df-gd-rightinv simplbi syl 3jca cB cF cL cA cR
    gd-reflections-equal-imp.assoc gd-assoc-imp syl eqcomd eqtrd cA cB cL cE
    cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cR cF co cE cL cF cA cB
    cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cR cE cF
    wgd-rightinv cA cR cF co cE wceq cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv simpr cA cB cR cE cF wgd-rightinv cR cB wcel cA cR cF co cE
    wceq cA cB cR cE cF df-gd-rightinv simprbi syl oveq2d eqtrd cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv wa cL cB wcel cL cE cF co cL wceq
    cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cL cE cF
    wgd-leftinv cL cB wcel cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv simpl cA cB cL cE cF wgd-leftinv cL cB wcel cL cA cF co cE
    wceq cA cB cL cE cF df-gd-leftinv simplbi syl cL cB cE cF
    gd-reflections-equal-imp.neutral gd-neutral-right-imp syl eqtrd
  $.
$}
${
  $( GOD1PRF:14355:15253. The common witness satisfies both equations. $)
  gd-reflection-from-sides-imp.assoc $e |- GodAssoc ( F , B ) $.
  gd-reflection-from-sides-imp.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-reflection-from-sides-imp.a $e |- A e. B $.
  gd-reflection-from-sides-imp $p |- ( ( GodLeftInv ( L , A , E , F , B ) /\
    GodRightInv ( R , A , E , F , B ) ) -> GodInv ( L , A , E , F , B ) ) $=
    cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cL cE cF
    wgd-leftinv cA cB cL cE cF wgd-rightinv wa cA cB cL cE cF wgd-inv cA cB cL
    cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cB cL cE cF
    wgd-leftinv cA cB cL cE cF wgd-rightinv cA cB cL cE cF wgd-leftinv cA cB
    cR cE cF wgd-rightinv simpl cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cL cB wcel cA cL cF co cE wceq wa cA cB cL cE cF
    wgd-rightinv cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cL
    cB wcel cA cL cF co cE wceq cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cA cB cL cE cF wgd-leftinv cL cB wcel cA cB cL cE cF
    wgd-leftinv cA cB cR cE cF wgd-rightinv simpl cA cB cL cE cF wgd-leftinv
    cL cB wcel cL cA cF co cE wceq cA cB cL cE cF df-gd-leftinv simplbi syl cA
    cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cA cR cF co cA cL
    cF co cE cA cB cL cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv wa cR cL
    cA cF cA cB cR cE cF cL gd-reflection-from-sides-imp.assoc
    gd-reflection-from-sides-imp.neutral gd-reflection-from-sides-imp.a
    gd-reflections-equal-imp oveq2d cA cB cL cE cF wgd-leftinv cA cB cR cE cF
    wgd-rightinv wa cA cB cR cE cF wgd-rightinv cA cR cF co cE wceq cA cB cL
    cE cF wgd-leftinv cA cB cR cE cF wgd-rightinv simpr cA cB cR cE cF
    wgd-rightinv cR cB wcel cA cR cF co cE wceq cA cB cR cE cF df-gd-rightinv
    simprbi syl eqtr3d jca cA cB cL cE cF df-gd-rightinv sylibr jca cA cB cL
    cE cF df-gd-inv sylibr
  $.
$}
${
  $( GOD1TEXT:13917:14355. Existential equivalence. $)
  $d u v $.
  $d u v A $.
  $d u v B $.
  $d u v E $.
  $d u v F $.
  gd-invertible-iff-sides.assoc $e |- GodAssoc ( F , B ) $.
  gd-invertible-iff-sides.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-invertible-iff-sides.a $e |- A e. B $.
  gd-invertible-iff-sides $p |- ( GodInvertible ( A , E , F , B ) <-> ( E. u
    e. B GodLeftInv ( u , A , E , F , B ) /\ E. v e. B GodRightInv ( v , A , E
    , F , B ) ) ) $=
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-leftinv vu cB wrex cA cB
    vv cv cE cF wgd-rightinv vv cB wrex wa cA cB cE cF wgd-invertible cA cB vu
    cv cE cF wgd-leftinv vu cB wrex cA cB vv cv cE cF wgd-rightinv vv cB wrex
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-inv vu cB wrex cA cB vu
    cv cE cF wgd-leftinv vu cB wrex vu cA cB cE cF df-gd-invertible cA cB vu
    cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv vu cB cA cB vu cv cE cF
    wgd-inv cA cB vu cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB
    vu cv cE cF df-gd-inv simplbi reximi sylbi cA cB cE cF wgd-invertible cA
    cB vv cv cE cF wgd-inv vv cB wrex cA cB vv cv cE cF wgd-rightinv vv cB
    wrex vv cA cB cE cF df-gd-invertible cA cB vv cv cE cF wgd-inv cA cB vv cv
    cE cF wgd-rightinv vv cB cA cB vv cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-leftinv cA cB vv cv cE cF wgd-rightinv cA cB vv cv cE cF df-gd-inv
    simprbi reximi sylbi jca cA cB vu cv cE cF wgd-leftinv vu cB wrex cA cB vv
    cv cE cF wgd-rightinv vv cB wrex wa cA cB vu cv cE cF wgd-inv vu cB wrex
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-leftinv vu cB wrex cA cB
    vv cv cE cF wgd-rightinv vv cB wrex wa cA cB vu cv cE cF wgd-leftinv cA cB
    vv cv cE cF wgd-rightinv wa vv cB wrex vu cB wrex cA cB vu cv cE cF
    wgd-inv vu cB wrex cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-rightinv wa vv cB wrex vu cB wrex cA cB vu cv cE cF wgd-leftinv vu cB
    wrex cA cB vv cv cE cF wgd-rightinv vv cB wrex wa cA cB vu cv cE cF
    wgd-leftinv cA cB vv cv cE cF wgd-rightinv vu vv cB cB reeanv bicomi cA cB
    vu cv cE cF wgd-leftinv cA cB vv cv cE cF wgd-rightinv wa vv cB wrex cA cB
    vu cv cE cF wgd-inv vu cB cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-rightinv wa cA cB vu cv cE cF wgd-inv vv cB cA cB vv cv cE cF vu cv
    gd-invertible-iff-sides.assoc gd-invertible-iff-sides.neutral
    gd-invertible-iff-sides.a gd-reflection-from-sides-imp rexlimivw reximi
    sylbi vu cA cB cE cF df-gd-invertible sylibr impbii
  $.
$}
${
  $( GOD1TEXT:13917:14355. Uniqueness with a two-sided witness. $)
  $d u v $.
  $d u v A $.
  $d u v B $.
  $d u v E $.
  $d u v F $.
  gd-invertible-unique-left.assoc $e |- GodAssoc ( F , B ) $.
  gd-invertible-unique-left.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-invertible-unique-left.a $e |- A e. B $.
  gd-invertible-unique-left $p |- ( GodInvertible ( A , E , F , B ) -> E! u e.
    B GodLeftInv ( u , A , E , F , B ) ) $=
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-leftinv vu cv vv cv wceq wi vv cB wral wa vu cB wrex cA cB vu cv cE cF
    wgd-leftinv vu cB wreu cA cB cE cF wgd-invertible cA cB vu cv cE cF
    wgd-inv vu cB wrex cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-leftinv vu cv vv cv wceq wi vv cB wral wa vu cB wrex vu cA cB cE cF
    df-gd-invertible cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv
    cA cB vv cv cE cF wgd-leftinv vu cv vv cv wceq wi vv cB wral wa vu cB cA
    cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-leftinv vu cv vv cv wceq wi vv cB wral cA cB vu cv cE cF wgd-inv cA cB
    vu cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE cF
    df-gd-inv simplbi cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-leftinv
    vu cv vv cv wceq wi vv cB cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-leftinv vu cv vv cv wceq cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-leftinv wa cA cB vv cv cE cF wgd-leftinv cA cB vu cv cE cF
    wgd-rightinv wa vu cv vv cv wceq cA cB vu cv cE cF wgd-inv cA cB vv cv cE
    cF wgd-leftinv wa cA cB vv cv cE cF wgd-leftinv cA cB vu cv cE cF
    wgd-rightinv cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-leftinv simpr
    cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-leftinv wa cA cB vu cv cE
    cF wgd-inv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE cF wgd-inv cA cB
    vv cv cE cF wgd-leftinv simpl cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF
    wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE cF df-gd-inv
    simprbi syl jca cA cB vu cv cE cF vv cv gd-invertible-unique-left.assoc
    gd-invertible-unique-left.neutral gd-invertible-unique-left.a
    gd-reflections-equal-imp syl ex ralrimivw jca reximi sylbi cA cB vu cv cE
    cF wgd-leftinv cA cB vv cv cE cF wgd-leftinv vu vv cB vu cv vv cv wceq vu
    cv cB wcel vu cv cA cF co cE wceq wa vv cv cB wcel vv cv cA cF co cE wceq
    wa cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF wgd-leftinv vu cv vv cv
    wceq vu cv cB wcel vv cv cB wcel vu cv cA cF co cE wceq vv cv cA cF co cE
    wceq vu cv vv cv cB eleq1 vu cv vv cv wceq vu cv cA cF co vv cv cA cF co
    cE vu cv vv cv cA cF oveq1 eqeq1d anbi12d cA cB vu cv cE cF wgd-leftinv vu
    cv cB wcel vu cv cA cF co cE wceq wa wb vu cv vv cv wceq cA cB vu cv cE cF
    df-gd-leftinv a1i cA cB vv cv cE cF wgd-leftinv vv cv cB wcel vv cv cA cF
    co cE wceq wa wb vu cv vv cv wceq cA cB vv cv cE cF df-gd-leftinv a1i
    3bitr4d reu8 sylibr
  $.
$}
${
  $( GOD1TEXT:13917:14355. Uniqueness with a two-sided witness. $)
  $d u v $.
  $d u v A $.
  $d u v B $.
  $d u v E $.
  $d u v F $.
  gd-invertible-unique-right.assoc $e |- GodAssoc ( F , B ) $.
  gd-invertible-unique-right.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-invertible-unique-right.a $e |- A e. B $.
  gd-invertible-unique-right $p |- ( GodInvertible ( A , E , F , B ) -> E! u
    e. B GodRightInv ( u , A , E , F , B ) ) $=
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-rightinv cA cB vv cv cE
    cF wgd-rightinv vu cv vv cv wceq wi vv cB wral wa vu cB wrex cA cB vu cv
    cE cF wgd-rightinv vu cB wreu cA cB cE cF wgd-invertible cA cB vu cv cE cF
    wgd-inv vu cB wrex cA cB vu cv cE cF wgd-rightinv cA cB vv cv cE cF
    wgd-rightinv vu cv vv cv wceq wi vv cB wral wa vu cB wrex vu cA cB cE cF
    df-gd-invertible cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-rightinv
    cA cB vv cv cE cF wgd-rightinv vu cv vv cv wceq wi vv cB wral wa vu cB cA
    cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-rightinv cA cB vv cv cE cF
    wgd-rightinv vu cv vv cv wceq wi vv cB wral cA cB vu cv cE cF wgd-inv cA
    cB vu cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE
    cF df-gd-inv simprbi cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-rightinv vu cv vv cv wceq wi vv cB cA cB vu cv cE cF wgd-inv cA cB vv
    cv cE cF wgd-rightinv vu cv vv cv wceq cA cB vu cv cE cF wgd-inv cA cB vv
    cv cE cF wgd-rightinv wa vv cv vu cv cA cB vu cv cE cF wgd-inv cA cB vv cv
    cE cF wgd-rightinv wa cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-rightinv wa vv cv vu cv wceq cA cB vu cv cE cF wgd-inv cA cB vv cv cE
    cF wgd-rightinv wa cA cB vu cv cE cF wgd-leftinv cA cB vv cv cE cF
    wgd-rightinv cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-rightinv wa
    cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv cA cB vu cv cE cF
    wgd-inv cA cB vv cv cE cF wgd-rightinv simpl cA cB vu cv cE cF wgd-inv cA
    cB vu cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE
    cF df-gd-inv simplbi syl cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-rightinv simpr jca cA cB vv cv cE cF vu cv
    gd-invertible-unique-right.assoc gd-invertible-unique-right.neutral
    gd-invertible-unique-right.a gd-reflections-equal-imp syl eqcomd ex
    ralrimivw jca reximi sylbi cA cB vu cv cE cF wgd-rightinv cA cB vv cv cE
    cF wgd-rightinv vu vv cB vu cv vv cv wceq vu cv cB wcel cA vu cv cF co cE
    wceq wa vv cv cB wcel cA vv cv cF co cE wceq wa cA cB vu cv cE cF
    wgd-rightinv cA cB vv cv cE cF wgd-rightinv vu cv vv cv wceq vu cv cB wcel
    vv cv cB wcel cA vu cv cF co cE wceq cA vv cv cF co cE wceq vu cv vv cv cB
    eleq1 vu cv vv cv wceq cA vu cv cF co cA vv cv cF co cE vu cv vv cv cA cF
    oveq2 eqeq1d anbi12d cA cB vu cv cE cF wgd-rightinv vu cv cB wcel cA vu cv
    cF co cE wceq wa wb vu cv vv cv wceq cA cB vu cv cE cF df-gd-rightinv a1i
    cA cB vv cv cE cF wgd-rightinv vv cv cB wcel cA vv cv cF co cE wceq wa wb
    vu cv vv cv wceq cA cB vv cv cE cF df-gd-rightinv a1i 3bitr4d reu8 sylibr
  $.
$}
${
  $( GOD1TEXT:13917:14355. Uniqueness with a two-sided witness. $)
  $d u v $.
  $d u v A $.
  $d u v B $.
  $d u v E $.
  $d u v F $.
  gd-invertible-unique-reflection.assoc $e |- GodAssoc ( F , B ) $.
  gd-invertible-unique-reflection.neutral $e |- GodNeutral ( E , F , B ) $.
  gd-invertible-unique-reflection.a $e |- A e. B $.
  gd-invertible-unique-reflection $p |- ( GodInvertible ( A , E , F , B ) ->
    E! u e. B GodInv ( u , A , E , F , B ) ) $=
    cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-inv vu cv vv cv wceq wi vv cB wral wa vu cB wrex cA cB vu cv cE cF
    wgd-inv vu cB wreu cA cB cE cF wgd-invertible cA cB vu cv cE cF wgd-inv vu
    cB wrex cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv vu cv vv cv
    wceq wi vv cB wral wa vu cB wrex vu cA cB cE cF df-gd-invertible cA cB vu
    cv cE cF wgd-inv cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv vu cv
    vv cv wceq wi vv cB wral wa vu cB cA cB vu cv cE cF wgd-inv cA cB vu cv cE
    cF wgd-inv cA cB vv cv cE cF wgd-inv vu cv vv cv wceq wi vv cB wral cA cB
    vu cv cE cF wgd-inv id cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv
    vu cv vv cv wceq wi vv cB cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-inv vu cv vv cv wceq cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF
    wgd-inv wa cA cB vv cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv wa
    vu cv vv cv wceq cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv wa cA
    cB vv cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vu cv cE
    cF wgd-inv cA cB vv cv cE cF wgd-inv wa cA cB vv cv cE cF wgd-inv cA cB vv
    cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv
    simpr cA cB vv cv cE cF wgd-inv cA cB vv cv cE cF wgd-leftinv cA cB vv cv
    cE cF wgd-rightinv cA cB vv cv cE cF df-gd-inv simplbi syl cA cB vu cv cE
    cF wgd-inv cA cB vv cv cE cF wgd-inv wa cA cB vu cv cE cF wgd-inv cA cB vu
    cv cE cF wgd-rightinv cA cB vu cv cE cF wgd-inv cA cB vv cv cE cF wgd-inv
    simpl cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv cA cB vu cv
    cE cF wgd-rightinv cA cB vu cv cE cF df-gd-inv simprbi syl jca cA cB vu cv
    cE cF vv cv gd-invertible-unique-reflection.assoc
    gd-invertible-unique-reflection.neutral gd-invertible-unique-reflection.a
    gd-reflections-equal-imp syl ex ralrimivw jca reximi sylbi cA cB vu cv cE
    cF wgd-inv cA cB vv cv cE cF wgd-inv vu vv cB vu cv vv cv wceq cA cB vu cv
    cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv wa cA cB vv cv cE cF
    wgd-leftinv cA cB vv cv cE cF wgd-rightinv wa cA cB vu cv cE cF wgd-inv cA
    cB vv cv cE cF wgd-inv vu cv vv cv wceq cA cB vu cv cE cF wgd-leftinv cA
    cB vv cv cE cF wgd-leftinv cA cB vu cv cE cF wgd-rightinv cA cB vv cv cE
    cF wgd-rightinv vu cv vv cv wceq vu cv cB wcel vu cv cA cF co cE wceq wa
    vv cv cB wcel vv cv cA cF co cE wceq wa cA cB vu cv cE cF wgd-leftinv cA
    cB vv cv cE cF wgd-leftinv vu cv vv cv wceq vu cv cB wcel vv cv cB wcel vu
    cv cA cF co cE wceq vv cv cA cF co cE wceq vu cv vv cv cB eleq1 vu cv vv
    cv wceq vu cv cA cF co vv cv cA cF co cE vu cv vv cv cA cF oveq1 eqeq1d
    anbi12d cA cB vu cv cE cF wgd-leftinv vu cv cB wcel vu cv cA cF co cE wceq
    wa wb vu cv vv cv wceq cA cB vu cv cE cF df-gd-leftinv a1i cA cB vv cv cE
    cF wgd-leftinv vv cv cB wcel vv cv cA cF co cE wceq wa wb vu cv vv cv wceq
    cA cB vv cv cE cF df-gd-leftinv a1i 3bitr4d vu cv vv cv wceq vu cv cB wcel
    cA vu cv cF co cE wceq wa vv cv cB wcel cA vv cv cF co cE wceq wa cA cB vu
    cv cE cF wgd-rightinv cA cB vv cv cE cF wgd-rightinv vu cv vv cv wceq vu
    cv cB wcel vv cv cB wcel cA vu cv cF co cE wceq cA vv cv cF co cE wceq vu
    cv vv cv cB eleq1 vu cv vv cv wceq cA vu cv cF co cA vv cv cF co cE vu cv
    vv cv cA cF oveq2 eqeq1d anbi12d cA cB vu cv cE cF wgd-rightinv vu cv cB
    wcel cA vu cv cF co cE wceq wa wb vu cv vv cv wceq cA cB vu cv cE cF
    df-gd-rightinv a1i cA cB vv cv cE cF wgd-rightinv vv cv cB wcel cA vv cv
    cF co cE wceq wa wb vu cv vv cv wceq cA cB vv cv cE cF df-gd-rightinv a1i
    3bitr4d anbi12d cA cB vu cv cE cF wgd-inv cA cB vu cv cE cF wgd-leftinv cA
    cB vu cv cE cF wgd-rightinv wa wb vu cv vv cv wceq cA cB vu cv cE cF
    df-gd-inv a1i cA cB vv cv cE cF wgd-inv cA cB vv cv cE cF wgd-leftinv cA
    cB vv cv cE cF wgd-rightinv wa wb vu cv vv cv wceq cA cB vv cv cE cF
    df-gd-inv a1i 3bitr4d reu8 sylibr
  $.
$}

${
  $( GOD1TEXT:6974:7699. Equal-width consecutive rows in the row-major enumeration. $)
  $d x y t $.
  $d x y t B $.
  $d x y t F $.
  $d x y t G $.
  $d x y t H $.
  $d x y t N $.
  $d x y t Q $.
  gd-rectangular-fold.law $e |- GodLaw ( F , B ) $.
  gd-rectangular-fold.assoc $e |- GodAssoc ( F , B ) $.
  gd-rectangular-fold.rows $e |- N e. NN $.
  gd-rectangular-fold.cols $e |- Q e. NN $.
  gd-rectangular-fold.entries $e |- G : ( 1 ... ( N x. Q ) ) --> B $.
  gd-rectangular-fold.first $e |- ( H ` 1 ) = ( seq 1 ( F , G ) ` Q ) $.
  gd-rectangular-fold.rowsums $e |- A. y e. ( 1 ..^ N ) ( H ` ( y + 1 ) ) = ( seq ( ( y x. Q ) + 1 ) ( F , G ) ` ( ( y + 1 ) x. Q ) ) $.
  gd-rectangular-fold $p |- ( seq 1 ( F , G ) ` ( N x. Q ) ) = ( seq 1 ( F , H
    ) ` N ) $=
    cN vt cn vt cv cQ cmul co cmpt cfv cF cG c1 cseq cfv cN cQ cmul co cF cG
    c1 cseq cfv cN cF cH c1 cseq cfv cN vt cn vt cv cQ cmul co cmpt cfv cN cQ
    cmul co cF cG c1 cseq wtru cN vt cn vt cv cQ cmul co cmpt cfv cN cQ cmul
    co wceq tru wtru vt cN vt cv cQ cmul co cN cQ cmul co cn vt cn vt cv cQ
    cmul co cmpt cn wtru vt cn vt cv cQ cmul co cmpt eqidd vt cv cN wceq vt cv
    cQ cmul co cN cQ cmul co wceq wtru vt cv cN wceq vt cv cN cQ cQ cmul vt cv
    cN wceq id cQ cQ wceq vt cv cN wceq cQ eqid a1i oveq12d adantl cN cn wcel
    wtru gd-rectangular-fold.rows a1i wtru cN cQ cN cn wcel wtru
    gd-rectangular-fold.rows a1i cQ cn wcel wtru gd-rectangular-fold.cols a1i
    nnmulcld fvmptd ax-mp fveq2i vx vy cB vt cn vt cv cQ cmul co cmpt cF cG cH
    cN gd-rectangular-fold.law gd-rectangular-fold.assoc cN cn wcel cN c1 cuz
    cfv wcel gd-rectangular-fold.rows cn c1 cuz cfv cN nnuz eleq2i mpbi c1 cH
    cfv cQ cF cG c1 cseq cfv c1 vt cn vt cv cQ cmul co cmpt cfv cF cG c1 cseq
    cfv gd-rectangular-fold.first c1 vt cn vt cv cQ cmul co cmpt cfv cQ cF cG
    c1 cseq wtru c1 vt cn vt cv cQ cmul co cmpt cfv cQ wceq tru wtru c1 vt cn
    vt cv cQ cmul co cmpt cfv c1 cQ cmul co cQ wtru vt c1 vt cv cQ cmul co c1
    cQ cmul co cn vt cn vt cv cQ cmul co cmpt cn wtru vt cn vt cv cQ cmul co
    cmpt eqidd vt cv c1 wceq vt cv cQ cmul co c1 cQ cmul co wceq wtru vt cv c1
    wceq vt cv c1 cQ cQ cmul vt cv c1 wceq id cQ cQ wceq vt cv c1 wceq cQ eqid
    a1i oveq12d adantl c1 cn wcel wtru 1nn a1i wtru c1 cQ c1 cn wcel wtru 1nn
    a1i cQ cn wcel wtru gd-rectangular-fold.cols a1i nnmulcld fvmptd wtru cQ
    wtru cQ cQ cn wcel wtru gd-rectangular-fold.cols a1i nncnd mullidd eqtrd
    ax-mp fveq2i eqtr4i vy cv vt cn vt cv cQ cmul co cmpt cfv c1 cuz cfv wcel
    vy c1 cN cfzo co vy cv c1 cN cfzo co wcel vy cv vt cn vt cv cQ cmul co
    cmpt cfv vy cv cQ cmul co c1 cuz cfv vy cv c1 cN cfzo co wcel vt vy cv vt
    cv cQ cmul co vy cv cQ cmul co cn vt cn vt cv cQ cmul co cmpt cn vy cv c1
    cN cfzo co wcel vt cn vt cv cQ cmul co cmpt eqidd vt cv vy cv wceq vt cv
    cQ cmul co vy cv cQ cmul co wceq vy cv c1 cN cfzo co wcel vt cv vy cv wceq
    vt cv vy cv cQ cQ cmul vt cv vy cv wceq id cQ cQ wceq vt cv vy cv wceq cQ
    eqid a1i oveq12d adantl vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy
    cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy
    cv c1 cN cfzo co wcel vy cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv
    wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i
    sylibr cQ cn wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i
    nnmulcld fvmptd vy cv c1 cN cfzo co wcel vy cv cQ cmul co cn wcel vy cv cQ
    cmul co c1 cuz cfv wcel vy cv c1 cN cfzo co wcel vy cv cQ vy cv c1 cN cfzo
    co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz
    cfv vy cv nnuz eleq2i sylibr cQ cn wcel vy cv c1 cN cfzo co wcel
    gd-rectangular-fold.cols a1i nnmulcld cn c1 cuz cfv vy cv cQ cmul co nnuz
    eleq2i sylib eqeltrd rgen vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt
    cfv vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co cuz cfv wcel vy c1
    cN cfzo co vy cv c1 cN cfzo co wcel vy cv c1 caddc co vt cn vt cv cQ cmul
    co cmpt cfv vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co cuz cfv wcel
    cQ vy cv cQ cmul co caddc co c1 vy cv cQ cmul co caddc co cuz cfv wcel vy
    cv c1 cN cfzo co wcel cQ c1 cuz cfv wcel vy cv cQ cmul co cz wcel cQ vy cv
    cQ cmul co caddc co c1 vy cv cQ cmul co caddc co cuz cfv wcel cQ c1 cuz
    cfv wcel vy cv c1 cN cfzo co wcel cQ cn wcel cQ c1 cuz cfv wcel
    gd-rectangular-fold.cols cn c1 cuz cfv cQ nnuz eleq2i mpbi a1i vy cv c1 cN
    cfzo co wcel vy cv cQ cmul co cn wcel vy cv cQ cmul co cz wcel vy cv c1 cN
    cfzo co wcel vy cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv
    cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr cQ cn
    wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld vy cv
    cQ cmul co nnz syl vy cv cQ cmul co c1 cQ eluzadd syl2anc vy cv c1 cN cfzo
    co wcel vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv cQ vy cv cQ cmul
    co caddc co vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co cuz cfv c1
    vy cv cQ cmul co caddc co cuz cfv vy cv c1 cN cfzo co wcel vy cv c1 caddc
    co vt cn vt cv cQ cmul co cmpt cfv vy cv c1 caddc co cQ cmul co cQ vy cv
    cQ cmul co caddc co vy cv c1 cN cfzo co wcel vt vy cv c1 caddc co vt cv cQ
    cmul co vy cv c1 caddc co cQ cmul co cn vt cn vt cv cQ cmul co cmpt cn vy
    cv c1 cN cfzo co wcel vt cn vt cv cQ cmul co cmpt eqidd vt cv vy cv c1
    caddc co wceq vt cv cQ cmul co vy cv c1 caddc co cQ cmul co wceq vy cv c1
    cN cfzo co wcel vt cv vy cv c1 caddc co wceq vt cv vy cv c1 caddc co cQ cQ
    cmul vt cv vy cv c1 caddc co wceq id cQ cQ wceq vt cv vy cv c1 caddc co
    wceq cQ eqid a1i oveq12d adantl vy cv c1 cN cfzo co wcel vy cv cn wcel vy
    cv c1 caddc co cn wcel vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy
    cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy
    cv peano2nn syl vy cv c1 cN cfzo co wcel vy cv c1 caddc co cQ vy cv c1 cN
    cfzo co wcel vy cv cn wcel vy cv c1 caddc co cn wcel vy cv c1 cN cfzo co
    wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv
    vy cv nnuz eleq2i sylibr vy cv peano2nn syl cQ cn wcel vy cv c1 cN cfzo co
    wcel gd-rectangular-fold.cols a1i nnmulcld fvmptd vy cv c1 cN cfzo co wcel
    vy cv c1 caddc co cQ cmul co vy cv cQ cmul co c1 cQ cmul co caddc co vy cv
    cQ cmul co cQ caddc co cQ vy cv cQ cmul co caddc co vy cv c1 cN cfzo co
    wcel vy cv c1 cQ vy cv c1 cN cfzo co wcel vy cv vy cv c1 cN cfzo co wcel
    vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy
    cv nnuz eleq2i sylibr nncnd vy cv c1 cN cfzo co wcel c1 c1 cn wcel vy cv
    c1 cN cfzo co wcel 1nn a1i nncnd vy cv c1 cN cfzo co wcel cQ cQ cn wcel vy
    cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nncnd adddird vy cv c1
    cN cfzo co wcel vy cv cQ cmul co vy cv cQ cmul co c1 cQ cmul co cQ caddc
    vy cv c1 cN cfzo co wcel vy cv cQ cmul co eqidd vy cv c1 cN cfzo co wcel
    cQ vy cv c1 cN cfzo co wcel cQ cQ cn wcel vy cv c1 cN cfzo co wcel
    gd-rectangular-fold.cols a1i nncnd mullidd oveq12d vy cv c1 cN cfzo co
    wcel vy cv cQ cmul co cQ vy cv c1 cN cfzo co wcel vy cv cQ cmul co vy cv
    c1 cN cfzo co wcel vy cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel
    vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr
    cQ cn wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld
    nncnd vy cv c1 cN cfzo co wcel cQ cQ cn wcel vy cv c1 cN cfzo co wcel
    gd-rectangular-fold.cols a1i nncnd addcomd 3eqtrd eqtrd vy cv c1 cN cfzo
    co wcel vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co c1 vy cv cQ cmul
    co caddc co cuz vy cv c1 cN cfzo co wcel vy cv vt cn vt cv cQ cmul co cmpt
    cfv c1 caddc co vy cv cQ cmul co c1 caddc co c1 vy cv cQ cmul co caddc co
    vy cv c1 cN cfzo co wcel vy cv vt cn vt cv cQ cmul co cmpt cfv vy cv cQ
    cmul co c1 c1 caddc vy cv c1 cN cfzo co wcel vt vy cv vt cv cQ cmul co vy
    cv cQ cmul co cn vt cn vt cv cQ cmul co cmpt cn vy cv c1 cN cfzo co wcel
    vt cn vt cv cQ cmul co cmpt eqidd vt cv vy cv wceq vt cv cQ cmul co vy cv
    cQ cmul co wceq vy cv c1 cN cfzo co wcel vt cv vy cv wceq vt cv vy cv cQ
    cQ cmul vt cv vy cv wceq id cQ cQ wceq vt cv vy cv wceq cQ eqid a1i
    oveq12d adantl vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn
    wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy cv c1
    cN cfzo co wcel vy cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy
    cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr cQ
    cn wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld
    fvmptd vy cv c1 cN cfzo co wcel c1 eqidd oveq12d vy cv c1 cN cfzo co wcel
    vy cv cQ cmul co c1 vy cv c1 cN cfzo co wcel vy cv cQ cmul co vy cv c1 cN
    cfzo co wcel vy cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv
    cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr cQ cn
    wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld nncnd
    vy cv c1 cN cfzo co wcel c1 c1 cn wcel vy cv c1 cN cfzo co wcel 1nn a1i
    nncnd addcomd eqtrd fveq2d eleq12d mpbird rgen vx cv cG cfv cB wcel vx c1
    vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv cfz co wral vy c1 cN
    cfzo co vy cv c1 cN cfzo co wcel vx cv cG cfv cB wcel vx c1 vy cv c1 caddc
    co vt cn vt cv cQ cmul co cmpt cfv cfz co vy cv c1 cN cfzo co wcel vx cv
    c1 vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv cfz co wcel wa c1 cN
    cQ cmul co cfz co cB vx cv cG c1 cN cQ cmul co cfz co cB cG wf vy cv c1 cN
    cfzo co wcel vx cv c1 vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv
    cfz co wcel wa gd-rectangular-fold.entries a1i vy cv c1 cN cfzo co wcel c1
    vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv cfz co c1 cN cQ cmul co
    cfz co vx cv vy cv c1 cN cfzo co wcel c1 vy cv c1 caddc co vt cn vt cv cQ
    cmul co cmpt cfv cfz co c1 cN cQ cmul co cfz co wss c1 vy cv c1 caddc co
    cQ cmul co cfz co c1 cN cQ cmul co cfz co wss vy cv c1 cN cfzo co wcel cN
    cQ cmul co vy cv c1 caddc co cQ cmul co cuz cfv wcel c1 vy cv c1 caddc co
    cQ cmul co cfz co c1 cN cQ cmul co cfz co wss vy cv c1 cN cfzo co wcel vy
    cv c1 caddc co cQ cmul co cz wcel cN cQ cmul co cz wcel vy cv c1 caddc co
    cQ cmul co cN cQ cmul co cle wbr w3a cN cQ cmul co vy cv c1 caddc co cQ
    cmul co cuz cfv wcel vy cv c1 cN cfzo co wcel vy cv c1 caddc co cQ cmul co
    cz wcel cN cQ cmul co cz wcel vy cv c1 caddc co cQ cmul co cN cQ cmul co
    cle wbr vy cv c1 cN cfzo co wcel vy cv c1 caddc co cQ cmul co cn wcel vy
    cv c1 caddc co cQ cmul co cz wcel vy cv c1 cN cfzo co wcel vy cv c1 caddc
    co cQ vy cv c1 cN cfzo co wcel vy cv cn wcel vy cv c1 caddc co cn wcel vy
    cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN
    elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy cv peano2nn syl cQ cn
    wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld vy cv
    c1 caddc co cQ cmul co nnz syl vy cv c1 cN cfzo co wcel cN cQ cmul co cn
    wcel cN cQ cmul co cz wcel vy cv c1 cN cfzo co wcel cN cQ cN cn wcel vy cv
    c1 cN cfzo co wcel gd-rectangular-fold.rows a1i cQ cn wcel vy cv c1 cN
    cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld cN cQ cmul co nnz syl
    vy cv c1 cN cfzo co wcel vy cv c1 caddc co cN cle wbr vy cv c1 caddc co cQ
    cmul co cN cQ cmul co cle wbr vy cv c1 cN elfzop1le2 vy cv c1 cN cfzo co
    wcel vy cv c1 caddc co cN cQ vy cv c1 cN cfzo co wcel vy cv c1 caddc co vy
    cv c1 cN cfzo co wcel vy cv cn wcel vy cv c1 caddc co cn wcel vy cv c1 cN
    cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1
    cuz cfv vy cv nnuz eleq2i sylibr vy cv peano2nn syl nnred vy cv c1 cN cfzo
    co wcel cN cN cn wcel vy cv c1 cN cfzo co wcel gd-rectangular-fold.rows
    a1i nnred vy cv c1 cN cfzo co wcel cQ cQ cn wcel vy cv c1 cN cfzo co wcel
    gd-rectangular-fold.cols a1i nnrpd lemul1d mpbid 3jca vy cv c1 caddc co cQ
    cmul co cN cQ cmul co eluz2 sylibr vy cv c1 caddc co cQ cmul co c1 cN cQ
    cmul co fzss2 syl vy cv c1 cN cfzo co wcel c1 vy cv c1 caddc co vt cn vt
    cv cQ cmul co cmpt cfv cfz co c1 vy cv c1 caddc co cQ cmul co cfz co c1 cN
    cQ cmul co cfz co vy cv c1 cN cfzo co wcel c1 c1 vy cv c1 caddc co vt cn
    vt cv cQ cmul co cmpt cfv vy cv c1 caddc co cQ cmul co cfz vy cv c1 cN
    cfzo co wcel c1 eqidd vy cv c1 cN cfzo co wcel vt vy cv c1 caddc co vt cv
    cQ cmul co vy cv c1 caddc co cQ cmul co cn vt cn vt cv cQ cmul co cmpt cn
    vy cv c1 cN cfzo co wcel vt cn vt cv cQ cmul co cmpt eqidd vt cv vy cv c1
    caddc co wceq vt cv cQ cmul co vy cv c1 caddc co cQ cmul co wceq vy cv c1
    cN cfzo co wcel vt cv vy cv c1 caddc co wceq vt cv vy cv c1 caddc co cQ cQ
    cmul vt cv vy cv c1 caddc co wceq id cQ cQ wceq vt cv vy cv c1 caddc co
    wceq cQ eqid a1i oveq12d adantl vy cv c1 cN cfzo co wcel vy cv cn wcel vy
    cv c1 caddc co cn wcel vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy
    cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy
    cv peano2nn syl vy cv c1 cN cfzo co wcel vy cv c1 caddc co cQ vy cv c1 cN
    cfzo co wcel vy cv cn wcel vy cv c1 caddc co cn wcel vy cv c1 cN cfzo co
    wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv
    vy cv nnuz eleq2i sylibr vy cv peano2nn syl cQ cn wcel vy cv c1 cN cfzo co
    wcel gd-rectangular-fold.cols a1i nnmulcld fvmptd oveq12d sseq1d mpbird
    sselda ffvelcdmd ralrimiva rgen vy cv c1 caddc co cH cfv vy cv c1 caddc co
    vt cn vt cv cQ cmul co cmpt cfv cF cG vy cv vt cn vt cv cQ cmul co cmpt
    cfv c1 caddc co cseq cfv wceq vy c1 cN cfzo co vy cv c1 cN cfzo co wcel vy
    cv c1 caddc co cH cfv vy cv c1 caddc co cQ cmul co cF cG vy cv cQ cmul co
    c1 caddc co cseq cfv vy cv c1 caddc co vt cn vt cv cQ cmul co cmpt cfv cF
    cG vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co cseq cfv vy cv c1
    caddc co cH cfv vy cv c1 caddc co cQ cmul co cF cG vy cv cQ cmul co c1
    caddc co cseq cfv wceq vy c1 cN cfzo co wral vy cv c1 cN cfzo co wcel vy
    cv c1 caddc co cH cfv vy cv c1 caddc co cQ cmul co cF cG vy cv cQ cmul co
    c1 caddc co cseq cfv wceq wi gd-rectangular-fold.rowsums vy cv c1 caddc co
    cH cfv vy cv c1 caddc co cQ cmul co cF cG vy cv cQ cmul co c1 caddc co
    cseq cfv wceq vy c1 cN cfzo co rsp ax-mp vy cv c1 cN cfzo co wcel vy cv c1
    caddc co vt cn vt cv cQ cmul co cmpt cfv vy cv c1 caddc co cQ cmul co cF
    cG vy cv vt cn vt cv cQ cmul co cmpt cfv c1 caddc co cseq cF cG vy cv cQ
    cmul co c1 caddc co cseq vy cv c1 cN cfzo co wcel vy cv vt cn vt cv cQ
    cmul co cmpt cfv c1 caddc co vy cv cQ cmul co c1 caddc co cF cG vy cv c1
    cN cfzo co wcel vy cv vt cn vt cv cQ cmul co cmpt cfv vy cv cQ cmul co c1
    c1 caddc vy cv c1 cN cfzo co wcel vt vy cv vt cv cQ cmul co vy cv cQ cmul
    co cn vt cn vt cv cQ cmul co cmpt cn vy cv c1 cN cfzo co wcel vt cn vt cv
    cQ cmul co cmpt eqidd vt cv vy cv wceq vt cv cQ cmul co vy cv cQ cmul co
    wceq vy cv c1 cN cfzo co wcel vt cv vy cv wceq vt cv vy cv cQ cQ cmul vt
    cv vy cv wceq id cQ cQ wceq vt cv vy cv wceq cQ eqid a1i oveq12d adantl vy
    cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN
    elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr vy cv c1 cN cfzo co wcel vy
    cv cQ vy cv c1 cN cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv
    c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i sylibr cQ cn wcel vy cv c1
    cN cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld fvmptd vy cv c1 cN
    cfzo co wcel c1 eqidd oveq12d seqeq1d vy cv c1 cN cfzo co wcel vt vy cv c1
    caddc co vt cv cQ cmul co vy cv c1 caddc co cQ cmul co cn vt cn vt cv cQ
    cmul co cmpt cn vy cv c1 cN cfzo co wcel vt cn vt cv cQ cmul co cmpt eqidd
    vt cv vy cv c1 caddc co wceq vt cv cQ cmul co vy cv c1 caddc co cQ cmul co
    wceq vy cv c1 cN cfzo co wcel vt cv vy cv c1 caddc co wceq vt cv vy cv c1
    caddc co cQ cQ cmul vt cv vy cv c1 caddc co wceq id cQ cQ wceq vt cv vy cv
    c1 caddc co wceq cQ eqid a1i oveq12d adantl vy cv c1 cN cfzo co wcel vy cv
    cn wcel vy cv c1 caddc co cn wcel vy cv c1 cN cfzo co wcel vy cv c1 cuz
    cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1 cuz cfv vy cv nnuz eleq2i
    sylibr vy cv peano2nn syl vy cv c1 cN cfzo co wcel vy cv c1 caddc co cQ vy
    cv c1 cN cfzo co wcel vy cv cn wcel vy cv c1 caddc co cn wcel vy cv c1 cN
    cfzo co wcel vy cv c1 cuz cfv wcel vy cv cn wcel vy cv c1 cN elfzouz cn c1
    cuz cfv vy cv nnuz eleq2i sylibr vy cv peano2nn syl cQ cn wcel vy cv c1 cN
    cfzo co wcel gd-rectangular-fold.cols a1i nnmulcld fvmptd fveq12d eqtr4d
    rgen gd-fold-group-rows eqtr3i
  $.
$}

${
  $( GOD1TEXT:6974:7699. Index the columns of a row from 1. $)
  $d x C $.
  $d x F $.
  $d x G $.
  $d x H $.
  $d x Q $.
  gd-fold-row-columns.width $e |- Q e. ( ZZ>= ` 1 ) $.
  gd-fold-row-columns.offset $e |- C e. ZZ $.
  gd-fold-row-columns.col $e |- A. x e. ( 1 ... Q ) ( H ` x ) = ( G ` ( x + C ) ) $.
  gd-fold-row-columns $p |- ( seq 1 ( F , H ) ` Q ) = ( seq ( C + 1 ) ( F , G
    ) ` ( C + Q ) ) $=
    cQ cF cH c1 cseq cfv cQ cC caddc co cF cG c1 cC caddc co cseq cfv cQ cC
    caddc co cF cG cC c1 caddc co cseq cfv cC cQ caddc co cF cG cC c1 caddc co
    cseq cfv wtru cQ cF cH c1 cseq cfv cQ cC caddc co cF cG c1 cC caddc co
    cseq cfv wceq tru wtru cF vx cH cG cC c1 cQ cQ c1 cuz cfv wcel wtru
    gd-fold-row-columns.width a1i cC cz wcel wtru gd-fold-row-columns.offset
    a1i vx cv c1 cQ cfz co wcel vx cv cH cfv vx cv cC caddc co cG cfv wceq
    wtru vx cv cH cfv vx cv cC caddc co cG cfv wceq vx c1 cQ cfz co wral vx cv
    c1 cQ cfz co wcel vx cv cH cfv vx cv cC caddc co cG cfv wceq wi
    gd-fold-row-columns.col vx cv cH cfv vx cv cC caddc co cG cfv wceq vx c1
    cQ cfz co rsp ax-mp adantl seqshft2 ax-mp cQ cC caddc co cF cG c1 cC caddc
    co cseq cF cG cC c1 caddc co cseq c1 cC caddc co cC c1 caddc co wceq cF cG
    c1 cC caddc co cseq cF cG cC c1 caddc co cseq wceq c1 cC c1 cz wcel c1 cc
    wcel 1z c1 zcn ax-mp cC cz wcel cC cc wcel gd-fold-row-columns.offset cC
    zcn ax-mp addcomi cF cG c1 cC caddc co cC c1 caddc co seqeq1 ax-mp fveq1i
    cQ cC caddc co cC cQ caddc co cF cG cC c1 caddc co cseq cQ cC cQ cz wcel
    cQ cc wcel cQ c1 cuz cfv wcel cQ cz wcel gd-fold-row-columns.width c1 cQ
    eluzelz ax-mp cQ zcn ax-mp cC cz wcel cC cc wcel
    gd-fold-row-columns.offset cC zcn ax-mp addcomi fveq2i 3eqtri
  $.
$}

${
  $( GOD1TEXT:9030:9646 A closed restriction defines a law on its carrier. $)
  $d x y $.
  $d x y B $.
  $d x y F $.
  gd-closed-restriction-law.set $e |- B e. _V $.
  gd-closed-restriction-law.subset $e |- B C_ C $.
  gd-closed-restriction-law.operation $e |- F : ( C X. C ) --> C $.
  gd-closed-restriction-law.closure $e |- ( ( x e. B /\ y e. B ) -> ( x F y ) e. B ) $.
  gd-closed-restriction-law $p |- GodLaw ( ( F |` ( B X. B ) ) , B ) $=
    cB cF cB cB cxp cres wgd-law cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    wa cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    gd-closed-restriction-law.set cB cB cxp cB cF cB cB cxp cres wf cF cB cB
    cxp cres cB cB cxp wfn vx cv vy cv cF cB cB cxp cres co cB wcel vy cB wral
    vx cB wral wa cF cB cB cxp cres cB cB cxp wfn vx cv vy cv cF cB cB cxp
    cres co cB wcel vy cB wral vx cB wral cB cB cxp cC cF cB cB cxp cres wf cF
    cB cB cxp cres cB cB cxp wfn cC cC cxp cC cF wf cB cB cxp cC cC cxp wss wa
    cB cB cxp cC cF cB cB cxp cres wf cC cC cxp cC cF wf cB cB cxp cC cC cxp
    wss gd-closed-restriction-law.operation cB cC wss cB cC wss wa cB cB cxp
    cC cC cxp wss cB cC wss cB cC wss gd-closed-restriction-law.subset
    gd-closed-restriction-law.subset pm3.2i cB cC cB cC xpss12 ax-mp pm3.2i cC
    cC cxp cC cB cB cxp cF fssres ax-mp cB cB cxp cC cF cB cB cxp cres ffn
    ax-mp vx cv vy cv cF cB cB cxp cres co cB wcel vx vy cB cB vx cv cB wcel
    vy cv cB wcel wa vx cv vy cv cF cB cB cxp cres co vx cv vy cv cF co cB vx
    cv vy cv cB cB cF ovres gd-closed-restriction-law.closure eqeltrd rgen2
    pm3.2i vx vy cB cB cB cF cB cB cxp cres ffnov mpbir pm3.2i cB cF cB cB cxp
    cres df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-addition-law $p |- GodLaw ( ( + |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy cz cc caddc zex zsscn ax-addf vx cv vy cv zaddcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-multiplication-law $p |- GodLaw ( ( x. |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy cz cc cmul zex zsscn ax-mulf vx cv vy cv zmulcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-subtraction-law $p |- GodLaw ( ( - |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy cz cc cmin zex zsscn subf vx cv vy cv zsubcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-addition-law $p |- GodLaw ( ( + |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy cq cc caddc qex qsscn ax-addf vx cv vy cv qaddcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-multiplication-law $p |- GodLaw ( ( x. |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy cq cc cmul qex qsscn ax-mulf vx cv vy cv qmulcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-subtraction-law $p |- GodLaw ( ( - |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy cq cc cmin qex qsscn subf vx cv vy cv qsubcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-addition-law $p |- GodLaw ( ( + |` ( RR X. RR ) ) , RR ) $=
    vx vy cr cc caddc reex ax-resscn ax-addf vx cv vy cv readdcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-multiplication-law $p |- GodLaw ( ( x. |` ( RR X. RR ) ) , RR ) $=
    vx vy cr cc cmul reex ax-resscn ax-mulf vx cv vy cv remulcl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-subtraction-law $p |- GodLaw ( ( - |` ( RR X. RR ) ) , RR ) $=
    vx vy cr cc cmin reex ax-resscn subf vx cv vy cv resubcl
    gd-closed-restriction-law
  $.
$}

${
  $( GOD1TEXT:9030:9646 Transfer associativity to the restricted operation. $)
  $d x y z $.
  $d x y z F $.
  $d x y z B $.
  gd-restriction-assoc.law $e |- GodLaw ( ( F |` ( B X. B ) ) , B ) $.
  gd-restriction-assoc.assoc $e |- ( ( x e. B /\ y e. B /\ z e. B ) -> ( x F ( y F z ) ) = ( ( x F y ) F z ) ) $.
  gd-restriction-assoc $p |- GodAssoc ( ( F |` ( B X. B ) ) , B ) $=
    cB cF cB cB cxp cres wgd-assoc vx cv vy cv vz cv cF cB cB cxp cres co cF
    cB cB cxp cres co vx cv vy cv cF cB cB cxp cres co vz cv cF cB cB cxp cres
    co wceq vz cB wral vy cB wral vx cB wral vx cv vy cv vz cv cF cB cB cxp
    cres co cF cB cB cxp cres co vx cv vy cv cF cB cB cxp cres co vz cv cF cB
    cB cxp cres co wceq vx vy vz cB cB cB vx cv cB wcel vy cv cB wcel vz cv cB
    wcel w3a vx cv vy cv vz cv cF cB cB cxp cres co cF cB cB cxp cres co vx cv
    vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co vx cv vy cv cF cB cB
    cxp cres co vz cv cF cB cB cxp cres co vx cv cB wcel vy cv cB wcel vz cv
    cB wcel w3a vx cv vy cv vz cv cF cB cB cxp cres co cF cB cB cxp cres co vx
    cv vy cv vz cv cF cB cB cxp cres co cF co vx cv vy cv vz cv cF co cF co vx
    cv cB wcel vy cv cB wcel vz cv cB wcel w3a vx cv vy cv vz cv cF cB cB cxp
    cres co cF cB vx cv cB wcel vy cv cB wcel vz cv cB wcel simp1 vx cv cB
    wcel vy cv cB wcel vz cv cB wcel w3a vy cv cB wcel vz cv cB wcel wa vy cv
    vz cv cF cB cB cxp cres co cB wcel vx cv cB wcel vy cv cB wcel vz cv cB
    wcel w3a vy cv cB wcel vz cv cB wcel vx cv cB wcel vy cv cB wcel vz cv cB
    wcel simp2 vx cv cB wcel vy cv cB wcel vz cv cB wcel simp3 jca vy cv vz cv
    cB cB cB cF cB cB cxp cres cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    cB cF cB cB cxp cres wgd-law cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    wa gd-restriction-assoc.law cB cF cB cB cxp cres df-gd-law mpbi simpri
    fovcl syl ovresd vx cv cB wcel vy cv cB wcel vz cv cB wcel w3a vy cv vz cv
    cF cB cB cxp cres co vy cv vz cv cF co vx cv cF vx cv cB wcel vy cv cB
    wcel vz cv cB wcel w3a vy cv vz cv cF cB vx cv cB wcel vy cv cB wcel vz cv
    cB wcel simp2 vx cv cB wcel vy cv cB wcel vz cv cB wcel simp3 ovresd
    oveq2d eqtrd gd-restriction-assoc.assoc vx cv cB wcel vy cv cB wcel vz cv
    cB wcel w3a vx cv vy cv cF cB cB cxp cres co vz cv cF cB cB cxp cres co vx
    cv vy cv cF co vz cv cF co vx cv cB wcel vy cv cB wcel vz cv cB wcel w3a
    vx cv vy cv cF cB cB cxp cres co vz cv cF cB cB cxp cres co vx cv vy cv cF
    cB cB cxp cres co vz cv cF co vx cv vy cv cF co vz cv cF co vx cv cB wcel
    vy cv cB wcel vz cv cB wcel w3a vx cv vy cv cF cB cB cxp cres co vz cv cF
    cB vx cv cB wcel vy cv cB wcel vz cv cB wcel w3a vx cv cB wcel vy cv cB
    wcel wa vx cv vy cv cF cB cB cxp cres co cB wcel vx cv cB wcel vy cv cB
    wcel vz cv cB wcel w3a vx cv cB wcel vy cv cB wcel vx cv cB wcel vy cv cB
    wcel vz cv cB wcel simp1 vx cv cB wcel vy cv cB wcel vz cv cB wcel simp2
    jca vx cv vy cv cB cB cB cF cB cB cxp cres cB cvv wcel cB cB cxp cB cF cB
    cB cxp cres wf cB cF cB cB cxp cres wgd-law cB cvv wcel cB cB cxp cB cF cB
    cB cxp cres wf wa gd-restriction-assoc.law cB cF cB cB cxp cres df-gd-law
    mpbi simpri fovcl syl vx cv cB wcel vy cv cB wcel vz cv cB wcel simp3
    ovresd vx cv cB wcel vy cv cB wcel vz cv cB wcel w3a vx cv vy cv cF cB cB
    cxp cres co vx cv vy cv cF co vz cv cF vx cv cB wcel vy cv cB wcel vz cv
    cB wcel w3a vx cv vy cv cF cB vx cv cB wcel vy cv cB wcel vz cv cB wcel
    simp1 vx cv cB wcel vy cv cB wcel vz cv cB wcel simp2 ovresd oveq1d eqtrd
    eqcomd 3eqtrd rgen3 vx vy vz cB cF cB cB cxp cres df-gd-assoc mpbir
  $.
$}
${
  $( GOD1TEXT:9030:9646 Transfer commutativity to the restricted operation. $)
  $d x y $.
  $d x y F $.
  $d x y B $.
  gd-restriction-comm.comm $e |- ( ( x e. B /\ y e. B ) -> ( x F y ) = ( y F x ) ) $.
  gd-restriction-comm $p |- GodComm ( ( F |` ( B X. B ) ) , B ) $=
    cB cF cB cB cxp cres wgd-comm vx cv vy cv cF cB cB cxp cres co vy cv vx cv
    cF cB cB cxp cres co wceq vy cB wral vx cB wral vx cv vy cv cF cB cB cxp
    cres co vy cv vx cv cF cB cB cxp cres co wceq vx vy cB cB vx cv cB wcel vy
    cv cB wcel wa vx cv vy cv cF cB cB cxp cres co vx cv vy cv cF co vy cv vx
    cv cF co vy cv vx cv cF cB cB cxp cres co vx cv cB wcel vy cv cB wcel wa
    vx cv vy cv cF cB vx cv cB wcel vy cv cB wcel simpl vx cv cB wcel vy cv cB
    wcel simpr ovresd gd-restriction-comm.comm vx cv cB wcel vy cv cB wcel wa
    vy cv vx cv cF cB cB cxp cres co vy cv vx cv cF co vx cv cB wcel vy cv cB
    wcel wa vy cv vx cv cF cB vx cv cB wcel vy cv cB wcel simpr vx cv cB wcel
    vy cv cB wcel simpl ovresd eqcomd 3eqtrd rgen2 vx vy cB cF cB cB cxp cres
    df-gd-comm mpbir
  $.
$}
${
  $( GOD1TEXT:9030:9646 Transfer the two identity equations to the restricted operation. $)
  $d x B $.
  $d x E $.
  $d x F $.
  gd-restriction-neutral.element $e |- E e. B $.
  gd-restriction-neutral.left $e |- ( x e. B -> ( E F x ) = x ) $.
  gd-restriction-neutral.right $e |- ( x e. B -> ( x F E ) = x ) $.
  gd-restriction-neutral $p |- GodNeutral ( E , ( F |` ( B X. B ) ) , B ) $=
    cB cE cF cB cB cxp cres wgd-neutral cE cB wcel cE vx cv cF cB cB cxp cres
    co vx cv wceq vx cv cE cF cB cB cxp cres co vx cv wceq wa vx cB wral wa cE
    cB wcel cE vx cv cF cB cB cxp cres co vx cv wceq vx cv cE cF cB cB cxp
    cres co vx cv wceq wa vx cB wral gd-restriction-neutral.element cE vx cv
    cF cB cB cxp cres co vx cv wceq vx cv cE cF cB cB cxp cres co vx cv wceq
    wa vx cB vx cv cB wcel cE vx cv cF cB cB cxp cres co vx cv wceq vx cv cE
    cF cB cB cxp cres co vx cv wceq vx cv cB wcel cE vx cv cF cB cB cxp cres
    co cE vx cv cF co vx cv vx cv cB wcel cE vx cv cF cB cE cB wcel vx cv cB
    wcel gd-restriction-neutral.element a1i vx cv cB wcel id ovresd
    gd-restriction-neutral.left eqtrd vx cv cB wcel vx cv cE cF cB cB cxp cres
    co vx cv cE cF co vx cv vx cv cB wcel vx cv cE cF cB vx cv cB wcel id cE
    cB wcel vx cv cB wcel gd-restriction-neutral.element a1i ovresd
    gd-restriction-neutral.right eqtrd jca rgen pm3.2i vx cB cE cF cB cB cxp
    cres df-gd-neutral mpbir
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-z-addition-assoc $p |- GodAssoc ( ( + |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy vz cz caddc gd-z-addition-law vx cv cz wcel vy cv cz wcel vz cv cz
    wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv vz cv caddc co
    caddc co vx cv cz wcel vy cv cz wcel vz cv cz wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv
    vz cv caddc co caddc co wceq vx cv cz wcel vx cv cc wcel vy cv cz wcel vy
    cv cc wcel vz cv cz wcel vz cv cc wcel cz cc vx cv zsscn sseli cz cc vy cv
    zsscn sseli cz cc vz cv zsscn sseli 3anim123i vx cv vy cv vz cv addass syl
    eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-addition-comm $p |- GodComm ( ( + |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy cz caddc vx cv cz wcel vy cv cz wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv caddc co vy cv vx cv caddc co wceq vx cv cz wcel vx cv cc
    wcel vy cv cz wcel vy cv cc wcel cz cc vx cv zsscn sseli cz cc vy cv zsscn
    sseli anim12i vx cv vy cv addcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-z-addition-neutral $p |- GodNeutral ( 0 , ( + |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx cz cc0 caddc 0z vx cv cz wcel vx cv cc wcel cc0 vx cv caddc co vx cv
    wceq cz cc vx cv zsscn sseli vx cv addlid syl vx cv cz wcel vx cv cc wcel
    vx cv cc0 caddc co vx cv wceq cz cc vx cv zsscn sseli vx cv addrid syl
    gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-z-multiplication-assoc $p |- GodAssoc ( ( x. |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy vz cz cmul gd-z-multiplication-law vx cv cz wcel vy cv cz wcel vz cv
    cz wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz cv cmul co
    cmul co vx cv cz wcel vy cv cz wcel vz cv cz wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz
    cv cmul co cmul co wceq vx cv cz wcel vx cv cc wcel vy cv cz wcel vy cv cc
    wcel vz cv cz wcel vz cv cc wcel cz cc vx cv zsscn sseli cz cc vy cv zsscn
    sseli cz cc vz cv zsscn sseli 3anim123i vx cv vy cv vz cv mulass syl
    eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-multiplication-comm $p |- GodComm ( ( x. |` ( ZZ X. ZZ ) ) , ZZ ) $=
    vx vy cz cmul vx cv cz wcel vy cv cz wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv cmul co vy cv vx cv cmul co wceq vx cv cz wcel vx cv cc
    wcel vy cv cz wcel vy cv cc wcel cz cc vx cv zsscn sseli cz cc vy cv zsscn
    sseli anim12i vx cv vy cv mulcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-z-multiplication-neutral $p |- GodNeutral ( 1 , ( x. |` ( ZZ X. ZZ ) ) ,
    ZZ ) $=
    vx cz c1 cmul 1z vx cv cz wcel vx cv cc wcel c1 vx cv cmul co vx cv wceq
    cz cc vx cv zsscn sseli vx cv mullid syl vx cv cz wcel vx cv cc wcel vx cv
    c1 cmul co vx cv wceq cz cc vx cv zsscn sseli vx cv mulrid syl
    gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-q-addition-assoc $p |- GodAssoc ( ( + |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy vz cq caddc gd-q-addition-law vx cv cq wcel vy cv cq wcel vz cv cq
    wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv vz cv caddc co
    caddc co vx cv cq wcel vy cv cq wcel vz cv cq wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv
    vz cv caddc co caddc co wceq vx cv cq wcel vx cv cc wcel vy cv cq wcel vy
    cv cc wcel vz cv cq wcel vz cv cc wcel cq cc vx cv qsscn sseli cq cc vy cv
    qsscn sseli cq cc vz cv qsscn sseli 3anim123i vx cv vy cv vz cv addass syl
    eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-addition-comm $p |- GodComm ( ( + |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy cq caddc vx cv cq wcel vy cv cq wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv caddc co vy cv vx cv caddc co wceq vx cv cq wcel vx cv cc
    wcel vy cv cq wcel vy cv cc wcel cq cc vx cv qsscn sseli cq cc vy cv qsscn
    sseli anim12i vx cv vy cv addcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-q-addition-neutral $p |- GodNeutral ( 0 , ( + |` ( QQ X. QQ ) ) , QQ ) $=
    vx cq cc0 caddc cc0 cz wcel cc0 cq wcel 0z cc0 zq ax-mp vx cv cq wcel vx
    cv cc wcel cc0 vx cv caddc co vx cv wceq cq cc vx cv qsscn sseli vx cv
    addlid syl vx cv cq wcel vx cv cc wcel vx cv cc0 caddc co vx cv wceq cq cc
    vx cv qsscn sseli vx cv addrid syl gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-q-multiplication-assoc $p |- GodAssoc ( ( x. |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy vz cq cmul gd-q-multiplication-law vx cv cq wcel vy cv cq wcel vz cv
    cq wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz cv cmul co
    cmul co vx cv cq wcel vy cv cq wcel vz cv cq wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz
    cv cmul co cmul co wceq vx cv cq wcel vx cv cc wcel vy cv cq wcel vy cv cc
    wcel vz cv cq wcel vz cv cc wcel cq cc vx cv qsscn sseli cq cc vy cv qsscn
    sseli cq cc vz cv qsscn sseli 3anim123i vx cv vy cv vz cv mulass syl
    eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-multiplication-comm $p |- GodComm ( ( x. |` ( QQ X. QQ ) ) , QQ ) $=
    vx vy cq cmul vx cv cq wcel vy cv cq wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv cmul co vy cv vx cv cmul co wceq vx cv cq wcel vx cv cc
    wcel vy cv cq wcel vy cv cc wcel cq cc vx cv qsscn sseli cq cc vy cv qsscn
    sseli anim12i vx cv vy cv mulcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-q-multiplication-neutral $p |- GodNeutral ( 1 , ( x. |` ( QQ X. QQ ) ) ,
    QQ ) $=
    vx cq c1 cmul 1q vx cv cq wcel vx cv cc wcel c1 vx cv cmul co vx cv wceq
    cq cc vx cv qsscn sseli vx cv mullid syl vx cv cq wcel vx cv cc wcel vx cv
    c1 cmul co vx cv wceq cq cc vx cv qsscn sseli vx cv mulrid syl
    gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-re-addition-assoc $p |- GodAssoc ( ( + |` ( RR X. RR ) ) , RR ) $=
    vx vy vz cr caddc gd-re-addition-law vx cv cr wcel vy cv cr wcel vz cv cr
    wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv vz cv caddc co
    caddc co vx cv cr wcel vy cv cr wcel vz cv cr wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv caddc co vz cv caddc co vx cv vy cv
    vz cv caddc co caddc co wceq vx cv cr wcel vx cv cc wcel vy cv cr wcel vy
    cv cc wcel vz cv cr wcel vz cv cc wcel cr cc vx cv ax-resscn sseli cr cc
    vy cv ax-resscn sseli cr cc vz cv ax-resscn sseli 3anim123i vx cv vy cv vz
    cv addass syl eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-addition-comm $p |- GodComm ( ( + |` ( RR X. RR ) ) , RR ) $=
    vx vy cr caddc vx cv cr wcel vy cv cr wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv caddc co vy cv vx cv caddc co wceq vx cv cr wcel vx cv cc
    wcel vy cv cr wcel vy cv cc wcel cr cc vx cv ax-resscn sseli cr cc vy cv
    ax-resscn sseli anim12i vx cv vy cv addcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-re-addition-neutral $p |- GodNeutral ( 0 , ( + |` ( RR X. RR ) ) , RR )
    $=
    vx cr cc0 caddc 0re vx cv cr wcel vx cv cc wcel cc0 vx cv caddc co vx cv
    wceq cr cc vx cv ax-resscn sseli vx cv addlid syl vx cv cr wcel vx cv cc
    wcel vx cv cc0 caddc co vx cv wceq cr cc vx cv ax-resscn sseli vx cv
    addrid syl gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-re-multiplication-assoc $p |- GodAssoc ( ( x. |` ( RR X. RR ) ) , RR ) $=
    vx vy vz cr cmul gd-re-multiplication-law vx cv cr wcel vy cv cr wcel vz
    cv cr wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz cv cmul co
    cmul co vx cv cr wcel vy cv cr wcel vz cv cr wcel w3a vx cv cc wcel vy cv
    cc wcel vz cv cc wcel w3a vx cv vy cv cmul co vz cv cmul co vx cv vy cv vz
    cv cmul co cmul co wceq vx cv cr wcel vx cv cc wcel vy cv cr wcel vy cv cc
    wcel vz cv cr wcel vz cv cc wcel cr cc vx cv ax-resscn sseli cr cc vy cv
    ax-resscn sseli cr cc vz cv ax-resscn sseli 3anim123i vx cv vy cv vz cv
    mulass syl eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-multiplication-comm $p |- GodComm ( ( x. |` ( RR X. RR ) ) , RR ) $=
    vx vy cr cmul vx cv cr wcel vy cv cr wcel wa vx cv cc wcel vy cv cc wcel
    wa vx cv vy cv cmul co vy cv vx cv cmul co wceq vx cv cr wcel vx cv cc
    wcel vy cv cr wcel vy cv cc wcel cr cc vx cv ax-resscn sseli cr cc vy cv
    ax-resscn sseli anim12i vx cv vy cv mulcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  gd-re-multiplication-neutral $p |- GodNeutral ( 1 , ( x. |` ( RR X. RR ) ) ,
    RR ) $=
    vx cr c1 cmul 1re vx cv cr wcel vx cv cc wcel c1 vx cv cmul co vx cv wceq
    cr cc vx cv ax-resscn sseli vx cv mullid syl vx cv cr wcel vx cv cc wcel
    vx cv c1 cmul co vx cv wceq cr cc vx cv ax-resscn sseli vx cv mulrid syl
    gd-restriction-neutral
  $.
$}

${
  $( GOD1TEXT:9030:9646 $)
  gd-one-differs-from-zero-minus-one $p |- -. 1 = ( 0 - 1 ) $=
    c1 cc0 c1 cmin co wne c1 cc0 c1 cmin co wceq wn cc0 c1 cmin co c1 c1 cneg
    cc0 c1 cmin co c1 c1 df-neg c1 c1 cneg c1 cneg c1 clt wbr c1 c1 cneg wne
    c1 cneg cc0 c1 neg1rr 0re 1re neg1lt0 0lt1 lttrii c1 cneg c1 neg1rr 1re
    ltnei ax-mp necomi eqnetrri necomi c1 cc0 c1 cmin co df-ne mpbi
  $.
$}
${
  $( GOD1TEXT:9030:9646 At 1 and 0 the two orders produce 1 and 0 minus 1. $)
  $d x y $.
  $d x y B $.
  gd-subtraction-not-comm.zero $e |- 0 e. B $.
  gd-subtraction-not-comm.one $e |- 1 e. B $.
  gd-subtraction-not-comm $p |- -. GodComm ( ( - |` ( B X. B ) ) , B ) $=
    cB cmin cB cB cxp cres wgd-comm c1 cc0 cmin cB cB cxp cres co cc0 c1 cmin
    cB cB cxp cres co wceq c1 cc0 cmin cB cB cxp cres co cc0 c1 cmin cB cB cxp
    cres co wceq c1 cc0 c1 cmin co wceq c1 cc0 c1 cmin co wne c1 cc0 c1 cmin
    co wceq wn cc0 c1 cmin co c1 c1 cneg cc0 c1 cmin co c1 c1 df-neg c1 c1
    cneg c1 cneg c1 clt wbr c1 c1 cneg wne c1 cneg cc0 c1 neg1rr 0re 1re
    neg1lt0 0lt1 lttrii c1 cneg c1 neg1rr 1re ltnei ax-mp necomi eqnetrri
    necomi c1 cc0 c1 cmin co df-ne mpbi c1 cc0 cmin cB cB cxp cres co cc0 c1
    cmin cB cB cxp cres co wceq c1 cc0 c1 cmin co wceq c1 cc0 cmin cB cB cxp
    cres co c1 cc0 c1 cmin cB cB cxp cres co cc0 c1 cmin co c1 cc0 cmin cB cB
    cxp cres co c1 cc0 cmin co c1 c1 cB wcel cc0 cB wcel wa c1 cc0 cmin cB cB
    cxp cres co c1 cc0 cmin co wceq c1 cB wcel cc0 cB wcel
    gd-subtraction-not-comm.one gd-subtraction-not-comm.zero pm3.2i c1 cc0 cB
    cB cmin ovres ax-mp 1m0e1 eqtri cc0 cB wcel c1 cB wcel wa cc0 c1 cmin cB
    cB cxp cres co cc0 c1 cmin co wceq cc0 cB wcel c1 cB wcel
    gd-subtraction-not-comm.zero gd-subtraction-not-comm.one pm3.2i cc0 c1 cB
    cB cmin ovres ax-mp eqeq12i biimpi mto cB cmin cB cB cxp cres wgd-comm vx
    cv vy cv cmin cB cB cxp cres co vy cv vx cv cmin cB cB cxp cres co wceq vy
    cB wral vx cB wral c1 cc0 cmin cB cB cxp cres co cc0 c1 cmin cB cB cxp
    cres co wceq cB cmin cB cB cxp cres wgd-comm vx cv vy cv cmin cB cB cxp
    cres co vy cv vx cv cmin cB cB cxp cres co wceq vy cB wral vx cB wral vx
    vy cB cmin cB cB cxp cres df-gd-comm biimpi c1 cB wcel cc0 cB wcel wa vx
    cv vy cv cmin cB cB cxp cres co vy cv vx cv cmin cB cB cxp cres co wceq vy
    cB wral vx cB wral c1 cc0 cmin cB cB cxp cres co cc0 c1 cmin cB cB cxp
    cres co wceq wi c1 cB wcel cc0 cB wcel gd-subtraction-not-comm.one
    gd-subtraction-not-comm.zero pm3.2i vx cv vy cv cmin cB cB cxp cres co vy
    cv vx cv cmin cB cB cxp cres co wceq c1 cc0 cmin cB cB cxp cres co cc0 c1
    cmin cB cB cxp cres co wceq c1 vy cv cmin cB cB cxp cres co vy cv c1 cmin
    cB cB cxp cres co wceq vx vy c1 cc0 cB cB vx cv c1 wceq vx cv vy cv cmin
    cB cB cxp cres co c1 vy cv cmin cB cB cxp cres co vy cv vx cv cmin cB cB
    cxp cres co vy cv c1 cmin cB cB cxp cres co vx cv c1 wceq vx cv c1 vy cv
    vy cv cmin cB cB cxp cres vx cv c1 wceq id vx cv c1 wceq vy cv eqidd
    oveq12d vx cv c1 wceq vy cv vy cv vx cv c1 cmin cB cB cxp cres vx cv c1
    wceq vy cv eqidd vx cv c1 wceq id oveq12d eqeq12d vy cv cc0 wceq c1 vy cv
    cmin cB cB cxp cres co c1 cc0 cmin cB cB cxp cres co vy cv c1 cmin cB cB
    cxp cres co cc0 c1 cmin cB cB cxp cres co vy cv cc0 wceq c1 c1 vy cv cc0
    cmin cB cB cxp cres vy cv cc0 wceq c1 eqidd vy cv cc0 wceq id oveq12d vy
    cv cc0 wceq vy cv cc0 c1 c1 cmin cB cB cxp cres vy cv cc0 wceq id vy cv
    cc0 wceq c1 eqidd oveq12d eqeq12d rspc2v ax-mp syl mto
  $.
$}
${
  $( GOD1TEXT:9030:9646 The two associations of three ones produce 1 and 0 minus 1. $)
  $d x y z $.
  $d x y z B $.
  gd-subtraction-not-assoc.zero $e |- 0 e. B $.
  gd-subtraction-not-assoc.one $e |- 1 e. B $.
  gd-subtraction-not-assoc $p |- -. GodAssoc ( ( - |` ( B X. B ) ) , B ) $=
    cB cmin cB cB cxp cres wgd-assoc c1 c1 c1 cmin cB cB cxp cres co cmin cB
    cB cxp cres co c1 c1 cmin cB cB cxp cres co c1 cmin cB cB cxp cres co wceq
    c1 c1 c1 cmin cB cB cxp cres co cmin cB cB cxp cres co c1 c1 cmin cB cB
    cxp cres co c1 cmin cB cB cxp cres co wceq c1 cc0 c1 cmin co wceq c1 cc0
    c1 cmin co wne c1 cc0 c1 cmin co wceq wn cc0 c1 cmin co c1 c1 cneg cc0 c1
    cmin co c1 c1 df-neg c1 c1 cneg c1 cneg c1 clt wbr c1 c1 cneg wne c1 cneg
    cc0 c1 neg1rr 0re 1re neg1lt0 0lt1 lttrii c1 cneg c1 neg1rr 1re ltnei
    ax-mp necomi eqnetrri necomi c1 cc0 c1 cmin co df-ne mpbi c1 c1 c1 cmin cB
    cB cxp cres co cmin cB cB cxp cres co c1 c1 cmin cB cB cxp cres co c1 cmin
    cB cB cxp cres co wceq c1 cc0 c1 cmin co wceq c1 c1 c1 cmin cB cB cxp cres
    co cmin cB cB cxp cres co c1 c1 c1 cmin cB cB cxp cres co c1 cmin cB cB
    cxp cres co cc0 c1 cmin co c1 c1 c1 cmin cB cB cxp cres co cmin cB cB cxp
    cres co c1 cc0 cmin cB cB cxp cres co c1 c1 c1 cmin cB cB cxp cres co cc0
    c1 cmin cB cB cxp cres c1 c1 cmin cB cB cxp cres co c1 c1 cmin co cc0 c1
    cB wcel c1 cB wcel wa c1 c1 cmin cB cB cxp cres co c1 c1 cmin co wceq c1
    cB wcel c1 cB wcel gd-subtraction-not-assoc.one
    gd-subtraction-not-assoc.one pm3.2i c1 c1 cB cB cmin ovres ax-mp c1 ax-1cn
    subidi eqtri oveq2i c1 cc0 cmin cB cB cxp cres co c1 cc0 cmin co c1 c1 cB
    wcel cc0 cB wcel wa c1 cc0 cmin cB cB cxp cres co c1 cc0 cmin co wceq c1
    cB wcel cc0 cB wcel gd-subtraction-not-assoc.one
    gd-subtraction-not-assoc.zero pm3.2i c1 cc0 cB cB cmin ovres ax-mp 1m0e1
    eqtri eqtri c1 c1 cmin cB cB cxp cres co c1 cmin cB cB cxp cres co cc0 c1
    cmin cB cB cxp cres co cc0 c1 cmin co c1 c1 cmin cB cB cxp cres co cc0 c1
    cmin cB cB cxp cres c1 c1 cmin cB cB cxp cres co c1 c1 cmin co cc0 c1 cB
    wcel c1 cB wcel wa c1 c1 cmin cB cB cxp cres co c1 c1 cmin co wceq c1 cB
    wcel c1 cB wcel gd-subtraction-not-assoc.one gd-subtraction-not-assoc.one
    pm3.2i c1 c1 cB cB cmin ovres ax-mp c1 ax-1cn subidi eqtri oveq1i cc0 cB
    wcel c1 cB wcel wa cc0 c1 cmin cB cB cxp cres co cc0 c1 cmin co wceq cc0
    cB wcel c1 cB wcel gd-subtraction-not-assoc.zero
    gd-subtraction-not-assoc.one pm3.2i cc0 c1 cB cB cmin ovres ax-mp eqtri
    eqeq12i biimpi mto cB cmin cB cB cxp cres wgd-assoc vx cv vy cv vz cv cmin
    cB cB cxp cres co cmin cB cB cxp cres co vx cv vy cv cmin cB cB cxp cres
    co vz cv cmin cB cB cxp cres co wceq vz cB wral vy cB wral vx cB wral c1
    c1 c1 cmin cB cB cxp cres co cmin cB cB cxp cres co c1 c1 cmin cB cB cxp
    cres co c1 cmin cB cB cxp cres co wceq cB cmin cB cB cxp cres wgd-assoc vx
    cv vy cv vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co vx cv vy cv
    cmin cB cB cxp cres co vz cv cmin cB cB cxp cres co wceq vz cB wral vy cB
    wral vx cB wral vx vy vz cB cmin cB cB cxp cres df-gd-assoc biimpi c1 cB
    wcel c1 cB wcel c1 cB wcel w3a vx cv vy cv vz cv cmin cB cB cxp cres co
    cmin cB cB cxp cres co vx cv vy cv cmin cB cB cxp cres co vz cv cmin cB cB
    cxp cres co wceq vz cB wral vy cB wral vx cB wral c1 c1 c1 cmin cB cB cxp
    cres co cmin cB cB cxp cres co c1 c1 cmin cB cB cxp cres co c1 cmin cB cB
    cxp cres co wceq wi c1 cB wcel c1 cB wcel c1 cB wcel c1 cB wcel c1 cB wcel
    c1 cB wcel w3a gd-subtraction-not-assoc.one gd-subtraction-not-assoc.one
    gd-subtraction-not-assoc.one c1 cB wcel c1 cB wcel c1 cB wcel w3a id mp3an
    vx cv vy cv vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co vx cv vy
    cv cmin cB cB cxp cres co vz cv cmin cB cB cxp cres co wceq c1 c1 c1 cmin
    cB cB cxp cres co cmin cB cB cxp cres co c1 c1 cmin cB cB cxp cres co c1
    cmin cB cB cxp cres co wceq c1 vy cv vz cv cmin cB cB cxp cres co cmin cB
    cB cxp cres co c1 vy cv cmin cB cB cxp cres co vz cv cmin cB cB cxp cres
    co wceq c1 c1 vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co c1 c1
    cmin cB cB cxp cres co vz cv cmin cB cB cxp cres co wceq vx vy vz c1 c1 c1
    cB cB cB vx cv c1 wceq vx cv vy cv vz cv cmin cB cB cxp cres co cmin cB cB
    cxp cres co c1 vy cv vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co
    vx cv vy cv cmin cB cB cxp cres co vz cv cmin cB cB cxp cres co c1 vy cv
    cmin cB cB cxp cres co vz cv cmin cB cB cxp cres co vx cv c1 wceq vx cv c1
    vy cv vz cv cmin cB cB cxp cres co vy cv vz cv cmin cB cB cxp cres co cmin
    cB cB cxp cres vx cv c1 wceq id vx cv c1 wceq vy cv vy cv vz cv vz cv cmin
    cB cB cxp cres vx cv c1 wceq vy cv eqidd vx cv c1 wceq vz cv eqidd oveq12d
    oveq12d vx cv c1 wceq vx cv vy cv cmin cB cB cxp cres co c1 vy cv cmin cB
    cB cxp cres co vz cv vz cv cmin cB cB cxp cres vx cv c1 wceq vx cv c1 vy
    cv vy cv cmin cB cB cxp cres vx cv c1 wceq id vx cv c1 wceq vy cv eqidd
    oveq12d vx cv c1 wceq vz cv eqidd oveq12d eqeq12d vy cv c1 wceq c1 vy cv
    vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co c1 c1 vz cv cmin cB cB
    cxp cres co cmin cB cB cxp cres co c1 vy cv cmin cB cB cxp cres co vz cv
    cmin cB cB cxp cres co c1 c1 cmin cB cB cxp cres co vz cv cmin cB cB cxp
    cres co vy cv c1 wceq c1 c1 vy cv vz cv cmin cB cB cxp cres co c1 vz cv
    cmin cB cB cxp cres co cmin cB cB cxp cres vy cv c1 wceq c1 eqidd vy cv c1
    wceq vy cv c1 vz cv vz cv cmin cB cB cxp cres vy cv c1 wceq id vy cv c1
    wceq vz cv eqidd oveq12d oveq12d vy cv c1 wceq c1 vy cv cmin cB cB cxp
    cres co c1 c1 cmin cB cB cxp cres co vz cv vz cv cmin cB cB cxp cres vy cv
    c1 wceq c1 c1 vy cv c1 cmin cB cB cxp cres vy cv c1 wceq c1 eqidd vy cv c1
    wceq id oveq12d vy cv c1 wceq vz cv eqidd oveq12d eqeq12d vz cv c1 wceq c1
    c1 vz cv cmin cB cB cxp cres co cmin cB cB cxp cres co c1 c1 c1 cmin cB cB
    cxp cres co cmin cB cB cxp cres co c1 c1 cmin cB cB cxp cres co vz cv cmin
    cB cB cxp cres co c1 c1 cmin cB cB cxp cres co c1 cmin cB cB cxp cres co
    vz cv c1 wceq c1 c1 c1 vz cv cmin cB cB cxp cres co c1 c1 cmin cB cB cxp
    cres co cmin cB cB cxp cres vz cv c1 wceq c1 eqidd vz cv c1 wceq c1 c1 vz
    cv c1 cmin cB cB cxp cres vz cv c1 wceq c1 eqidd vz cv c1 wceq id oveq12d
    oveq12d vz cv c1 wceq c1 c1 cmin cB cB cxp cres co c1 c1 cmin cB cB cxp
    cres co vz cv c1 cmin cB cB cxp cres vz cv c1 wceq c1 c1 c1 c1 cmin cB cB
    cxp cres vz cv c1 wceq c1 eqidd vz cv c1 wceq c1 eqidd oveq12d vz cv c1
    wceq id oveq12d eqeq12d rspc3v ax-mp syl mto
  $.
$}
${
  $( GOD1TEXT:9030:9646 A left identity would equal zero by evaluation at zero, and then fail at one. $)
  $d x u $.
  $d x B $.
  $d u B $.
  gd-subtraction-no-neutral.zero $e |- 0 e. B $.
  gd-subtraction-no-neutral.one $e |- 1 e. B $.
  gd-subtraction-no-neutral.subset $e |- B C_ CC $.
  gd-subtraction-no-neutral $p |- -. E. u e. B GodNeutral ( u , ( - |` ( B X.
    B ) ) , B ) $=
    cB vu cv cmin cB cB cxp cres wgd-neutral wn vu cB wral cB vu cv cmin cB cB
    cxp cres wgd-neutral vu cB wrex wn cB vu cv cmin cB cB cxp cres
    wgd-neutral wn vu cB cB vu cv cmin cB cB cxp cres wgd-neutral c1 cc0 c1
    cmin co wceq c1 cc0 c1 cmin co wne c1 cc0 c1 cmin co wceq wn cc0 c1 cmin
    co c1 c1 cneg cc0 c1 cmin co c1 c1 df-neg c1 c1 cneg c1 cneg c1 clt wbr c1
    c1 cneg wne c1 cneg cc0 c1 neg1rr 0re 1re neg1lt0 0lt1 lttrii c1 cneg c1
    neg1rr 1re ltnei ax-mp necomi eqnetrri necomi c1 cc0 c1 cmin co df-ne mpbi
    cB vu cv cmin cB cB cxp cres wgd-neutral vu cv c1 cmin co c1 cc0 c1 cmin
    co cB vu cv cmin cB cB cxp cres wgd-neutral vu cv c1 cmin cB cB cxp cres
    co vu cv c1 cmin co c1 cB vu cv cmin cB cB cxp cres wgd-neutral vu cv c1
    cmin cB cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv
    cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv
    wceq wa vx cB wral wa vu cv cB wcel cB vu cv cmin cB cB cxp cres
    wgd-neutral vu cv cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx
    cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB wral wa vx cB vu cv
    cmin cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel vu cv vx cv cmin cB
    cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa
    vx cB wral simpl syl c1 cB wcel cB vu cv cmin cB cB cxp cres wgd-neutral
    gd-subtraction-no-neutral.one a1i ovresd cB vu cv cmin cB cB cxp cres
    wgd-neutral vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c1 cmin cB cB cxp cres co c1 wceq cB vu cv cmin cB cB cxp cres wgd-neutral
    vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp
    cres co vx cv wceq wa vx cB wral vu cv vx cv cmin cB cB cxp cres co vx cv
    wceq vx cB wral cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel vu
    cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres
    co vx cv wceq wa vx cB wral wa vu cv vx cv cmin cB cB cxp cres co vx cv
    wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB wral cB vu cv
    cmin cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv cmin cB cB cxp
    cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB
    wral wa vx cB vu cv cmin cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel
    vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp
    cres co vx cv wceq wa vx cB wral simpr syl vu cv vx cv cmin cB cB cxp cres
    co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa vu cv vx cv
    cmin cB cB cxp cres co vx cv wceq vx cB vu cv vx cv cmin cB cB cxp cres co
    vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq simpl ralimi syl
    c1 cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c1 cmin cB cB cxp cres co c1 wceq wi gd-subtraction-no-neutral.one vu cv
    vx cv cmin cB cB cxp cres co vx cv wceq vu cv c1 cmin cB cB cxp cres co c1
    wceq vx c1 cB vx cv c1 wceq vu cv vx cv cmin cB cB cxp cres co vu cv c1
    cmin cB cB cxp cres co vx cv c1 vx cv c1 vu cv cmin cB cB cxp cres oveq2
    vx cv c1 wceq id eqeq12d rspcv ax-mp syl eqtr3d cB vu cv cmin cB cB cxp
    cres wgd-neutral vu cv cc0 c1 cmin cB vu cv cmin cB cB cxp cres
    wgd-neutral vu cv cc0 cmin co vu cv cc0 cB vu cv cmin cB cB cxp cres
    wgd-neutral vu cv cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel
    vu cv cc wcel cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel vu cv
    vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co
    vx cv wceq wa vx cB wral wa vu cv cB wcel cB vu cv cmin cB cB cxp cres
    wgd-neutral vu cv cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx
    cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB wral wa vx cB vu cv
    cmin cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel vu cv vx cv cmin cB
    cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa
    vx cB wral simpl syl cB cc vu cv gd-subtraction-no-neutral.subset sseli
    syl subid1d cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cc0 cmin cB cB
    cxp cres co vu cv cc0 cmin co cc0 cB vu cv cmin cB cB cxp cres wgd-neutral
    vu cv cc0 cmin cB cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel
    vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp
    cres co vx cv wceq wa vx cB wral wa vu cv cB wcel cB vu cv cmin cB cB cxp
    cres wgd-neutral vu cv cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv
    wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB wral wa vx cB
    vu cv cmin cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel vu cv vx cv
    cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv
    wceq wa vx cB wral simpl syl cc0 cB wcel cB vu cv cmin cB cB cxp cres
    wgd-neutral gd-subtraction-no-neutral.zero a1i ovresd cB vu cv cmin cB cB
    cxp cres wgd-neutral vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cB
    wral vu cv cc0 cmin cB cB cxp cres co cc0 wceq cB vu cv cmin cB cB cxp
    cres wgd-neutral vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv
    cmin cB cB cxp cres co vx cv wceq wa vx cB wral vu cv vx cv cmin cB cB cxp
    cres co vx cv wceq vx cB wral cB vu cv cmin cB cB cxp cres wgd-neutral vu
    cv cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin
    cB cB cxp cres co vx cv wceq wa vx cB wral wa vu cv vx cv cmin cB cB cxp
    cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq wa vx cB
    wral cB vu cv cmin cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv
    cmin cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv
    wceq wa vx cB wral wa vx cB vu cv cmin cB cB cxp cres df-gd-neutral biimpi
    vu cv cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cv vu cv
    cmin cB cB cxp cres co vx cv wceq wa vx cB wral simpr syl vu cv vx cv cmin
    cB cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq
    wa vu cv vx cv cmin cB cB cxp cres co vx cv wceq vx cB vu cv vx cv cmin cB
    cB cxp cres co vx cv wceq vx cv vu cv cmin cB cB cxp cres co vx cv wceq
    simpl ralimi syl cc0 cB wcel vu cv vx cv cmin cB cB cxp cres co vx cv wceq
    vx cB wral vu cv cc0 cmin cB cB cxp cres co cc0 wceq wi
    gd-subtraction-no-neutral.zero vu cv vx cv cmin cB cB cxp cres co vx cv
    wceq vu cv cc0 cmin cB cB cxp cres co cc0 wceq vx cc0 cB vx cv cc0 wceq vu
    cv vx cv cmin cB cB cxp cres co vu cv cc0 cmin cB cB cxp cres co vx cv cc0
    vx cv cc0 vu cv cmin cB cB cxp cres oveq2 vx cv cc0 wceq id eqeq12d rspcv
    ax-mp syl eqtr3d eqtr3d oveq1d eqtr3d mto rgenw cB vu cv cmin cB cB cxp
    cres wgd-neutral vu cB ralnex mpbi
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-z-subtraction-not-comm $p |- -. GodComm ( ( - |` ( ZZ X. ZZ ) ) , ZZ ) $=
    cz 0z 1z gd-subtraction-not-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-z-subtraction-not-assoc $p |- -. GodAssoc ( ( - |` ( ZZ X. ZZ ) ) , ZZ )
    $=
    cz 0z 1z gd-subtraction-not-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x u $.
  gd-z-subtraction-no-neutral $p |- -. E. u e. ZZ GodNeutral ( u , ( - |` ( ZZ
    X. ZZ ) ) , ZZ ) $=
    vu cz 0z 1z zsscn gd-subtraction-no-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-q-subtraction-not-comm $p |- -. GodComm ( ( - |` ( QQ X. QQ ) ) , QQ ) $=
    cq cc0 cz wcel cc0 cq wcel 0z cc0 zq ax-mp 1q gd-subtraction-not-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-q-subtraction-not-assoc $p |- -. GodAssoc ( ( - |` ( QQ X. QQ ) ) , QQ )
    $=
    cq cc0 cz wcel cc0 cq wcel 0z cc0 zq ax-mp 1q gd-subtraction-not-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x u $.
  gd-q-subtraction-no-neutral $p |- -. E. u e. QQ GodNeutral ( u , ( - |` ( QQ
    X. QQ ) ) , QQ ) $=
    vu cq cc0 cz wcel cc0 cq wcel 0z cc0 zq ax-mp 1q qsscn
    gd-subtraction-no-neutral
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y $.
  gd-re-subtraction-not-comm $p |- -. GodComm ( ( - |` ( RR X. RR ) ) , RR )
    $=
    cr 0re 1re gd-subtraction-not-comm
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x y z $.
  gd-re-subtraction-not-assoc $p |- -. GodAssoc ( ( - |` ( RR X. RR ) ) , RR )
    $=
    cr 0re 1re gd-subtraction-not-assoc
  $.
$}
${
  $( GOD1TEXT:9030:9646 $)
  $d x u $.
  gd-re-subtraction-no-neutral $p |- -. E. u e. RR GodNeutral ( u , ( - |` (
    RR X. RR ) ) , RR ) $=
    vu cr 0re 1re ax-resscn gd-subtraction-no-neutral
  $.
$}

${
  $( GOD1TEXT:9647:10296 Restrict a binary function and use closure to determine the codomain. $)
  $d x y $.
  $d x y B $.
  $d x y F $.
  gd-square-restriction-law.set $e |- B e. _V $.
  gd-square-restriction-law.left $e |- B C_ C $.
  gd-square-restriction-law.right $e |- B C_ E $.
  gd-square-restriction-law.function $e |- F Fn ( C X. E ) $.
  gd-square-restriction-law.closure $e |- ( ( x e. B /\ y e. B ) -> ( x F y ) e. B ) $.
  gd-square-restriction-law $p |- GodLaw ( ( F |` ( B X. B ) ) , B ) $=
    cB cF cB cB cxp cres wgd-law cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    wa cB cvv wcel cB cB cxp cB cF cB cB cxp cres wf
    gd-square-restriction-law.set cB cB cxp cB cF cB cB cxp cres wf cF cB cB
    cxp cres cB cB cxp wfn vx cv vy cv cF cB cB cxp cres co cB wcel vy cB wral
    vx cB wral wa cF cB cB cxp cres cB cB cxp wfn vx cv vy cv cF cB cB cxp
    cres co cB wcel vy cB wral vx cB wral cF cC cE cxp wfn cB cB cxp cC cE cxp
    wss wa cF cB cB cxp cres cB cB cxp wfn cF cC cE cxp wfn cB cB cxp cC cE
    cxp wss gd-square-restriction-law.function cB cC wss cB cE wss wa cB cB
    cxp cC cE cxp wss cB cC wss cB cE wss gd-square-restriction-law.left
    gd-square-restriction-law.right pm3.2i cB cC cB cE xpss12 ax-mp pm3.2i cC
    cE cxp cB cB cxp cF fnssres ax-mp vx cv vy cv cF cB cB cxp cres co cB wcel
    vx vy cB cB vx cv cB wcel vy cv cB wcel wa vx cv vy cv cF cB cB cxp cres
    co vx cv vy cv cF co cB vx cv vy cv cB cB cF ovres
    gd-square-restriction-law.closure eqeltrd rgen2 pm3.2i vx vy cB cB cB cF
    cB cB cxp cres ffnov mpbir pm3.2i cB cF cB cB cxp cres df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:9647:10296 The denominator ranges over the nonzero complex numbers. $)
  $d x y z $.
  gd-division-domain $p |- / Fn ( CC X. ( CC \ { 0 } ) ) $=
    vx vy cc cc cc0 csn cdif vy cv vz cv cmul co vx cv wceq vz cc crio cdiv vx
    vy vz df-div vy cv vz cv cmul co vx cv wceq vz cc riotaex fnmpoi
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-one-nonzero-rational $p |- 1 e. ( QQ \ { 0 } ) $=
    c1 cq cc0 csn cdif wcel c1 cq wcel c1 cc0 wne wa c1 cq wcel c1 cc0 wne 1q
    ax-1ne0 pm3.2i c1 cq cc0 eldifsn mpbir
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-two-nonzero-rational $p |- 2 e. ( QQ \ { 0 } ) $=
    c2 cq cc0 csn cdif wcel c2 cq wcel c2 cc0 wne wa c2 cq wcel c2 cc0 wne c2
    cz wcel c2 cq wcel 2z c2 zq ax-mp 2ne0 pm3.2i c2 cq cc0 eldifsn mpbir
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y $.
  gd-qstar-multiplication-law $p |- GodLaw ( ( x. |` ( ( QQ \ { 0 } ) X. ( QQ
    \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    vx vy cq cc0 csn cdif cc cmul cq cc0 csn cdif cq qex cq cc0 csn difss
    ssexi cq cc0 csn cdif cq cc cq cc0 csn difss qsscn sstri ax-mulf vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv vy cv cmul co cq
    wcel vx cv vy cv cmul co cc0 wne wa vx cv vy cv cmul co cq cc0 csn cdif
    wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv vy cv
    cmul co cq wcel vx cv vy cv cmul co cc0 wne vx cv cq cc0 csn cdif wcel vy
    cv cq cc0 csn cdif wcel wa vx cv cq wcel vy cv cq wcel wa vx cv vy cv cmul
    co cq wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv
    cq wcel vy cv cq wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif
    wcel wa vx cv cq wcel vx cv cc0 wne wa vx cv cq wcel vx cv cq cc0 csn cdif
    wcel vy cv cq cc0 csn cdif wcel wa vx cv cq cc0 csn cdif wcel vx cv cq
    wcel vx cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif
    wcel simpl vx cv cq cc0 csn cdif wcel vx cv cq wcel vx cv cc0 wne wa vx cv
    cq cc0 eldifsn biimpi syl vx cv cq wcel vx cv cc0 wne simpl syl vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cq wcel vy cv cc0
    wne wa vy cv cq wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel
    wa vy cv cq cc0 csn cdif wcel vy cv cq wcel vy cv cc0 wne wa vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel simpr vy cv cq cc0 csn cdif wcel
    vy cv cq wcel vy cv cc0 wne wa vy cv cq cc0 eldifsn biimpi syl vy cv cq
    wcel vy cv cc0 wne simpl syl jca vx cv vy cv qmulcl syl vx cv cq cc0 csn
    cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wa vy
    cv cc wcel vy cv cc0 wne wa wa vx cv vy cv cmul co cc0 wne vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cc wcel vx cv cc0 wne wa
    vy cv cc wcel vy cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel wa vx cv cc wcel vx cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv
    cq cc0 csn cdif wcel wa vx cv cq cc0 csn cdif wcel vx cv cc wcel vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel simpl cq cc0 csn cdif cc vx
    cv cq cc0 csn cdif cq cc cq cc0 csn difss qsscn sstri sseli syl vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cq wcel vx cv cc0
    wne wa vx cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel
    wa vx cv cq cc0 csn cdif wcel vx cv cq wcel vx cv cc0 wne wa vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel simpl vx cv cq cc0 csn cdif wcel
    vx cv cq wcel vx cv cc0 wne wa vx cv cq cc0 eldifsn biimpi syl vx cv cq
    wcel vx cv cc0 wne simpr syl jca vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel wa vy cv cc wcel vy cv cc0 wne vx cv cq cc0 csn cdif wcel vy
    cv cq cc0 csn cdif wcel wa vy cv cq cc0 csn cdif wcel vy cv cc wcel vx cv
    cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel simpr cq cc0 csn cdif cc
    vy cv cq cc0 csn cdif cq cc cq cc0 csn difss qsscn sstri sseli syl vx cv
    cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cq wcel vy cv cc0
    wne wa vy cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel
    wa vy cv cq cc0 csn cdif wcel vy cv cq wcel vy cv cc0 wne wa vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel simpr vy cv cq cc0 csn cdif wcel
    vy cv cq wcel vy cv cc0 wne wa vy cv cq cc0 eldifsn biimpi syl vy cv cq
    wcel vy cv cc0 wne simpr syl jca jca vx cv vy cv mulne0 syl jca vx cv vy
    cv cmul co cq cc0 csn cdif wcel vx cv vy cv cmul co cq wcel vx cv vy cv
    cmul co cc0 wne wa vx cv vy cv cmul co cq cc0 eldifsn biimpri syl
    gd-closed-restriction-law
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y $.
  gd-qstar-division-law $p |- GodLaw ( ( / |` ( ( QQ \ { 0 } ) X. ( QQ \ { 0 }
    ) ) ) , ( QQ \ { 0 } ) ) $=
    vx vy cq cc0 csn cdif cc cc cc0 csn cdif cdiv cq cc0 csn cdif cq qex cq
    cc0 csn difss ssexi cq cc0 csn cdif cq cc cq cc0 csn difss qsscn sstri vx
    cq cc0 csn cdif cc cc0 csn cdif vx cv cq cc0 csn cdif wcel vx cv cc wcel
    vx cv cc0 wne wa vx cv cc cc0 csn cdif wcel vx cv cq cc0 csn cdif wcel vx
    cv cc wcel vx cv cc0 wne cq cc0 csn cdif cc vx cv cq cc0 csn cdif cq cc cq
    cc0 csn difss qsscn sstri sseli vx cv cq cc0 csn cdif wcel vx cv cq wcel
    vx cv cc0 wne wa vx cv cc0 wne vx cv cq cc0 csn cdif wcel vx cv cq wcel vx
    cv cc0 wne wa vx cv cq cc0 eldifsn biimpi vx cv cq wcel vx cv cc0 wne
    simpr syl jca vx cv cc cc0 csn cdif wcel vx cv cc wcel vx cv cc0 wne wa vx
    cv cc cc0 eldifsn biimpri syl ssriv gd-division-domain vx cv cq cc0 csn
    cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv vy cv cdiv co cq wcel vx cv
    vy cv cdiv co cc0 wne wa vx cv vy cv cdiv co cq cc0 csn cdif wcel vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv vy cv cdiv co cq
    wcel vx cv vy cv cdiv co cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel wa vx cv cq wcel vy cv cq wcel vy cv cc0 wne w3a vx cv vy cv
    cdiv co cq wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa
    vx cv cq wcel vy cv cq wcel vy cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv
    cq cc0 csn cdif wcel wa vx cv cq wcel vx cv cc0 wne wa vx cv cq wcel vx cv
    cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cq cc0 csn cdif
    wcel vx cv cq wcel vx cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq
    cc0 csn cdif wcel simpl vx cv cq cc0 csn cdif wcel vx cv cq wcel vx cv cc0
    wne wa vx cv cq cc0 eldifsn biimpi syl vx cv cq wcel vx cv cc0 wne simpl
    syl vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cq wcel
    vy cv cc0 wne wa vy cv cq wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel wa vy cv cq cc0 csn cdif wcel vy cv cq wcel vy cv cc0 wne wa vx
    cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel simpr vy cv cq cc0 csn
    cdif wcel vy cv cq wcel vy cv cc0 wne wa vy cv cq cc0 eldifsn biimpi syl
    vy cv cq wcel vy cv cc0 wne simpl syl vx cv cq cc0 csn cdif wcel vy cv cq
    cc0 csn cdif wcel wa vy cv cq wcel vy cv cc0 wne wa vy cv cc0 wne vx cv cq
    cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cq cc0 csn cdif wcel
    vy cv cq wcel vy cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel simpr vy cv cq cc0 csn cdif wcel vy cv cq wcel vy cv cc0 wne wa
    vy cv cq cc0 eldifsn biimpi syl vy cv cq wcel vy cv cc0 wne simpr syl 3jca
    vx cv vy cv qdivcl syl vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif
    wcel wa vx cv cc wcel vx cv cc0 wne wa vy cv cc wcel vy cv cc0 wne wa wa
    vx cv vy cv cdiv co cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel wa vx cv cc wcel vx cv cc0 wne wa vy cv cc wcel vy cv cc0 wne wa
    vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cc wcel vx
    cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv
    cq cc0 csn cdif wcel vx cv cc wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel simpl cq cc0 csn cdif cc vx cv cq cc0 csn cdif cq cc cq cc0
    csn difss qsscn sstri sseli syl vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel wa vx cv cq wcel vx cv cc0 wne wa vx cv cc0 wne vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel wa vx cv cq cc0 csn cdif wcel vx
    cv cq wcel vx cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel simpl vx cv cq cc0 csn cdif wcel vx cv cq wcel vx cv cc0 wne wa
    vx cv cq cc0 eldifsn biimpi syl vx cv cq wcel vx cv cc0 wne simpr syl jca
    vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cc wcel vy
    cv cc0 wne vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv
    cq cc0 csn cdif wcel vy cv cc wcel vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel simpr cq cc0 csn cdif cc vy cv cq cc0 csn cdif cq cc cq cc0
    csn difss qsscn sstri sseli syl vx cv cq cc0 csn cdif wcel vy cv cq cc0
    csn cdif wcel wa vy cv cq wcel vy cv cc0 wne wa vy cv cc0 wne vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel wa vy cv cq cc0 csn cdif wcel vy
    cv cq wcel vy cv cc0 wne wa vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel simpr vy cv cq cc0 csn cdif wcel vy cv cq wcel vy cv cc0 wne wa
    vy cv cq cc0 eldifsn biimpi syl vy cv cq wcel vy cv cc0 wne simpr syl jca
    jca vx cv vy cv divne0 syl jca vx cv vy cv cdiv co cq cc0 csn cdif wcel vx
    cv vy cv cdiv co cq wcel vx cv vy cv cdiv co cc0 wne wa vx cv vy cv cdiv
    co cq cc0 eldifsn biimpri syl gd-square-restriction-law
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y z $.
  gd-qstar-multiplication-assoc $p |- GodAssoc ( ( x. |` ( ( QQ \ { 0 } ) X. (
    QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    vx vy vz cq cc0 csn cdif cmul gd-qstar-multiplication-law vx cv cq cc0 csn
    cdif wcel vy cv cq cc0 csn cdif wcel vz cv cq cc0 csn cdif wcel w3a vx cv
    vy cv cmul co vz cv cmul co vx cv vy cv vz cv cmul co cmul co vx cv cq cc0
    csn cdif wcel vy cv cq cc0 csn cdif wcel vz cv cq cc0 csn cdif wcel w3a vx
    cv cc wcel vy cv cc wcel vz cv cc wcel w3a vx cv vy cv cmul co vz cv cmul
    co vx cv vy cv vz cv cmul co cmul co wceq vx cv cq cc0 csn cdif wcel vx cv
    cc wcel vy cv cq cc0 csn cdif wcel vy cv cc wcel vz cv cq cc0 csn cdif
    wcel vz cv cc wcel cq cc0 csn cdif cc vx cv cq cc0 csn cdif cq cc cq cc0
    csn difss qsscn sstri sseli cq cc0 csn cdif cc vy cv cq cc0 csn cdif cq cc
    cq cc0 csn difss qsscn sstri sseli cq cc0 csn cdif cc vz cv cq cc0 csn
    cdif cq cc cq cc0 csn difss qsscn sstri sseli 3anim123i vx cv vy cv vz cv
    mulass syl eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y $.
  gd-qstar-multiplication-comm $p |- GodComm ( ( x. |` ( ( QQ \ { 0 } ) X. (
    QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    vx vy cq cc0 csn cdif cmul vx cv cq cc0 csn cdif wcel vy cv cq cc0 csn
    cdif wcel wa vx cv cc wcel vy cv cc wcel wa vx cv vy cv cmul co vy cv vx
    cv cmul co wceq vx cv cq cc0 csn cdif wcel vx cv cc wcel vy cv cq cc0 csn
    cdif wcel vy cv cc wcel cq cc0 csn cdif cc vx cv cq cc0 csn cdif cq cc cq
    cc0 csn difss qsscn sstri sseli cq cc0 csn cdif cc vy cv cq cc0 csn cdif
    cq cc cq cc0 csn difss qsscn sstri sseli anim12i vx cv vy cv mulcom syl
    gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-qstar-multiplication-neutral $p |- GodNeutral ( 1 , ( x. |` ( ( QQ \ { 0
    } ) X. ( QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    vx cq cc0 csn cdif c1 cmul c1 cq cc0 csn cdif wcel c1 cq wcel c1 cc0 wne
    wa c1 cq wcel c1 cc0 wne 1q ax-1ne0 pm3.2i c1 cq cc0 eldifsn mpbir vx cv
    cq cc0 csn cdif wcel vx cv cc wcel c1 vx cv cmul co vx cv wceq cq cc0 csn
    cdif cc vx cv cq cc0 csn cdif cq cc cq cc0 csn difss qsscn sstri sseli vx
    cv mullid syl vx cv cq cc0 csn cdif wcel vx cv cc wcel vx cv c1 cmul co vx
    cv wceq cq cc0 csn cdif cc vx cv cq cc0 csn cdif cq cc cq cc0 csn difss
    qsscn sstri sseli vx cv mulrid syl gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-division-no-zero-denominator $p |- -. <. A , 0 >. e. dom / $=
    cA cc0 cop cdiv cdm wcel cA cc0 cop cc cc cc0 csn cdif cxp wcel cA cc0 cop
    cc cc cc0 csn cdif cxp wcel cc0 cc cc0 csn cdif wcel cc0 cc neldifsn cA
    cc0 cc cc cc0 csn cdif opelxp2 mto cA cc0 cop cdiv cdm wcel cA cc0 cop cc
    cc cc0 csn cdif cxp wcel cdiv cdm cc cc cc0 csn cdif cxp cA cc0 cop cc cc
    cc0 csn cdif cxp cdiv gd-division-domain fndmi eleq2i biimpi mto
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-q-division-not-law $p |- -. GodLaw ( ( / |` ( QQ X. QQ ) ) , QQ ) $=
    cq cdiv cq cq cxp cres wgd-law c1 cc0 cop cdiv cdm wcel c1
    gd-division-no-zero-denominator cq cdiv cq cq cxp cres wgd-law c1 cc0 cop
    cdiv cq cq cxp cres cdm wcel c1 cc0 cop cdiv cdm wcel cq cdiv cq cq cxp
    cres wgd-law c1 cc0 cop cdiv cq cq cxp cres cdm wcel c1 cc0 cop cq cq cxp
    wcel c1 cc0 cop cq cq cxp wcel cq cdiv cq cq cxp cres wgd-law c1 cq wcel
    cc0 cq wcel c1 cc0 cop cq cq cxp wcel 1q cc0 cz wcel cc0 cq wcel 0z cc0 zq
    ax-mp c1 cc0 cq cq opelxpi mp2an a1i cq cdiv cq cq cxp cres wgd-law cdiv
    cq cq cxp cres cdm cq cq cxp c1 cc0 cop cq cdiv cq cq cxp cres wgd-law cq
    cq cxp cq cdiv cq cq cxp cres cq cdiv cq cq cxp cres wgd-law cq cvv wcel
    cq cq cxp cq cdiv cq cq cxp cres wf wa cq cq cxp cq cdiv cq cq cxp cres wf
    cq cdiv cq cq cxp cres wgd-law cq cvv wcel cq cq cxp cq cdiv cq cq cxp
    cres wf wa cq cdiv cq cq cxp cres df-gd-law biimpi cq cvv wcel cq cq cxp
    cq cdiv cq cq cxp cres wf simpr syl fdmd eleq2d mpbird cdiv cq cq cxp cres
    cdm cdiv cdm c1 cc0 cop cdiv cq cq cxp cres cdiv wss cdiv cq cq cxp cres
    cdm cdiv cdm wss cdiv cq cq cxp resss cdiv cq cq cxp cres cdiv dmss ax-mp
    sseli syl mto
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-two-differs-from-half $p |- -. 2 = ( 1 / 2 ) $=
    c2 c1 c2 cdiv co wne c2 c1 c2 cdiv co wceq wn c1 c2 cdiv co c2 clt wbr c2
    c1 c2 cdiv co wne c1 c2 cdiv co c1 c2 halfre 1re 2re halflt1 1lt2 lttrii
    c1 c2 cdiv co c2 halfre 2re ltnei ax-mp c2 c1 c2 cdiv co df-ne mpbi
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y $.
  $d x y B $.
  gd-division-witness-not-comm.one $e |- 1 e. B $.
  gd-division-witness-not-comm.two $e |- 2 e. B $.
  gd-division-witness-not-comm $p |- -. GodComm ( ( / |` ( B X. B ) ) , B ) $=
    cB cdiv cB cB cxp cres wgd-comm c2 c1 cdiv cB cB cxp cres co c1 c2 cdiv cB
    cB cxp cres co wceq c2 c1 cdiv cB cB cxp cres co c1 c2 cdiv cB cB cxp cres
    co wceq c2 c1 c2 cdiv co wceq c2 c1 c2 cdiv co wne c2 c1 c2 cdiv co wceq
    wn c1 c2 cdiv co c2 clt wbr c2 c1 c2 cdiv co wne c1 c2 cdiv co c1 c2
    halfre 1re 2re halflt1 1lt2 lttrii c1 c2 cdiv co c2 halfre 2re ltnei ax-mp
    c2 c1 c2 cdiv co df-ne mpbi c2 c1 cdiv cB cB cxp cres co c1 c2 cdiv cB cB
    cxp cres co wceq c2 c1 c2 cdiv co wceq c2 c1 cdiv cB cB cxp cres co c2 c1
    c2 cdiv cB cB cxp cres co c1 c2 cdiv co c2 c1 cdiv cB cB cxp cres co c2 c1
    cdiv co c2 c2 cB wcel c1 cB wcel wa c2 c1 cdiv cB cB cxp cres co c2 c1
    cdiv co wceq c2 cB wcel c1 cB wcel gd-division-witness-not-comm.two
    gd-division-witness-not-comm.one pm3.2i c2 c1 cB cB cdiv ovres ax-mp c2
    2cn div1i eqtri c1 cB wcel c2 cB wcel wa c1 c2 cdiv cB cB cxp cres co c1
    c2 cdiv co wceq c1 cB wcel c2 cB wcel gd-division-witness-not-comm.one
    gd-division-witness-not-comm.two pm3.2i c1 c2 cB cB cdiv ovres ax-mp
    eqeq12i biimpi mto cB cdiv cB cB cxp cres wgd-comm vx cv vy cv cdiv cB cB
    cxp cres co vy cv vx cv cdiv cB cB cxp cres co wceq vy cB wral vx cB wral
    c2 c1 cdiv cB cB cxp cres co c1 c2 cdiv cB cB cxp cres co wceq cB cdiv cB
    cB cxp cres wgd-comm vx cv vy cv cdiv cB cB cxp cres co vy cv vx cv cdiv
    cB cB cxp cres co wceq vy cB wral vx cB wral vx vy cB cdiv cB cB cxp cres
    df-gd-comm biimpi c2 cB wcel c1 cB wcel wa vx cv vy cv cdiv cB cB cxp cres
    co vy cv vx cv cdiv cB cB cxp cres co wceq vy cB wral vx cB wral c2 c1
    cdiv cB cB cxp cres co c1 c2 cdiv cB cB cxp cres co wceq wi c2 cB wcel c1
    cB wcel gd-division-witness-not-comm.two gd-division-witness-not-comm.one
    pm3.2i vx cv vy cv cdiv cB cB cxp cres co vy cv vx cv cdiv cB cB cxp cres
    co wceq c2 c1 cdiv cB cB cxp cres co c1 c2 cdiv cB cB cxp cres co wceq c2
    vy cv cdiv cB cB cxp cres co vy cv c2 cdiv cB cB cxp cres co wceq vx vy c2
    c1 cB cB vx cv c2 wceq vx cv vy cv cdiv cB cB cxp cres co c2 vy cv cdiv cB
    cB cxp cres co vy cv vx cv cdiv cB cB cxp cres co vy cv c2 cdiv cB cB cxp
    cres co vx cv c2 wceq vx cv c2 vy cv vy cv cdiv cB cB cxp cres vx cv c2
    wceq id vx cv c2 wceq vy cv eqidd oveq12d vx cv c2 wceq vy cv vy cv vx cv
    c2 cdiv cB cB cxp cres vx cv c2 wceq vy cv eqidd vx cv c2 wceq id oveq12d
    eqeq12d vy cv c1 wceq c2 vy cv cdiv cB cB cxp cres co c2 c1 cdiv cB cB cxp
    cres co vy cv c2 cdiv cB cB cxp cres co c1 c2 cdiv cB cB cxp cres co vy cv
    c1 wceq c2 c2 vy cv c1 cdiv cB cB cxp cres vy cv c1 wceq c2 eqidd vy cv c1
    wceq id oveq12d vy cv c1 wceq vy cv c1 c2 c2 cdiv cB cB cxp cres vy cv c1
    wceq id vy cv c1 wceq c2 eqidd oveq12d eqeq12d rspc2v ax-mp syl mto
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-qstar-division-not-comm $p |- -. GodComm ( ( / |` ( ( QQ \ { 0 } ) X. (
    QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    cq cc0 csn cdif c1 cq cc0 csn cdif wcel c1 cq wcel c1 cc0 wne wa c1 cq
    wcel c1 cc0 wne 1q ax-1ne0 pm3.2i c1 cq cc0 eldifsn mpbir c2 cq cc0 csn
    cdif wcel c2 cq wcel c2 cc0 wne wa c2 cq wcel c2 cc0 wne c2 cz wcel c2 cq
    wcel 2z c2 zq ax-mp 2ne0 pm3.2i c2 cq cc0 eldifsn mpbir
    gd-division-witness-not-comm
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  $d x y z $.
  $d x y z B $.
  gd-division-witness-not-assoc.one $e |- 1 e. B $.
  gd-division-witness-not-assoc.two $e |- 2 e. B $.
  gd-division-witness-not-assoc $p |- -. GodAssoc ( ( / |` ( B X. B ) ) , B )
    $=
    cB cdiv cB cB cxp cres wgd-assoc c2 c2 c2 cdiv cB cB cxp cres co cdiv cB
    cB cxp cres co c2 c2 cdiv cB cB cxp cres co c2 cdiv cB cB cxp cres co wceq
    c2 c2 c2 cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 c2 cdiv cB cB
    cxp cres co c2 cdiv cB cB cxp cres co wceq c2 c1 c2 cdiv co wceq c2 c1 c2
    cdiv co wne c2 c1 c2 cdiv co wceq wn c1 c2 cdiv co c2 clt wbr c2 c1 c2
    cdiv co wne c1 c2 cdiv co c1 c2 halfre 1re 2re halflt1 1lt2 lttrii c1 c2
    cdiv co c2 halfre 2re ltnei ax-mp c2 c1 c2 cdiv co df-ne mpbi c2 c2 c2
    cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 c2 cdiv cB cB cxp cres co
    c2 cdiv cB cB cxp cres co wceq c2 c1 c2 cdiv co wceq c2 c2 c2 cdiv cB cB
    cxp cres co cdiv cB cB cxp cres co c2 c2 c2 cdiv cB cB cxp cres co c2 cdiv
    cB cB cxp cres co c1 c2 cdiv co c2 c2 c2 cdiv cB cB cxp cres co cdiv cB cB
    cxp cres co c2 c1 cdiv cB cB cxp cres co c2 c2 c2 cdiv cB cB cxp cres co
    c1 c2 cdiv cB cB cxp cres c2 c2 cdiv cB cB cxp cres co c2 c2 cdiv co c1 c2
    cB wcel c2 cB wcel wa c2 c2 cdiv cB cB cxp cres co c2 c2 cdiv co wceq c2
    cB wcel c2 cB wcel gd-division-witness-not-assoc.two
    gd-division-witness-not-assoc.two pm3.2i c2 c2 cB cB cdiv ovres ax-mp
    2div2e1 eqtri oveq2i c2 c1 cdiv cB cB cxp cres co c2 c1 cdiv co c2 c2 cB
    wcel c1 cB wcel wa c2 c1 cdiv cB cB cxp cres co c2 c1 cdiv co wceq c2 cB
    wcel c1 cB wcel gd-division-witness-not-assoc.two
    gd-division-witness-not-assoc.one pm3.2i c2 c1 cB cB cdiv ovres ax-mp c2
    2cn div1i eqtri eqtri c2 c2 cdiv cB cB cxp cres co c2 cdiv cB cB cxp cres
    co c1 c2 cdiv cB cB cxp cres co c1 c2 cdiv co c2 c2 cdiv cB cB cxp cres co
    c1 c2 cdiv cB cB cxp cres c2 c2 cdiv cB cB cxp cres co c2 c2 cdiv co c1 c2
    cB wcel c2 cB wcel wa c2 c2 cdiv cB cB cxp cres co c2 c2 cdiv co wceq c2
    cB wcel c2 cB wcel gd-division-witness-not-assoc.two
    gd-division-witness-not-assoc.two pm3.2i c2 c2 cB cB cdiv ovres ax-mp
    2div2e1 eqtri oveq1i c1 cB wcel c2 cB wcel wa c1 c2 cdiv cB cB cxp cres co
    c1 c2 cdiv co wceq c1 cB wcel c2 cB wcel gd-division-witness-not-assoc.one
    gd-division-witness-not-assoc.two pm3.2i c1 c2 cB cB cdiv ovres ax-mp
    eqtri eqeq12i biimpi mto cB cdiv cB cB cxp cres wgd-assoc vx cv vy cv vz
    cv cdiv cB cB cxp cres co cdiv cB cB cxp cres co vx cv vy cv cdiv cB cB
    cxp cres co vz cv cdiv cB cB cxp cres co wceq vz cB wral vy cB wral vx cB
    wral c2 c2 c2 cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 c2 cdiv cB
    cB cxp cres co c2 cdiv cB cB cxp cres co wceq cB cdiv cB cB cxp cres
    wgd-assoc vx cv vy cv vz cv cdiv cB cB cxp cres co cdiv cB cB cxp cres co
    vx cv vy cv cdiv cB cB cxp cres co vz cv cdiv cB cB cxp cres co wceq vz cB
    wral vy cB wral vx cB wral vx vy vz cB cdiv cB cB cxp cres df-gd-assoc
    biimpi c2 cB wcel c2 cB wcel c2 cB wcel w3a vx cv vy cv vz cv cdiv cB cB
    cxp cres co cdiv cB cB cxp cres co vx cv vy cv cdiv cB cB cxp cres co vz
    cv cdiv cB cB cxp cres co wceq vz cB wral vy cB wral vx cB wral c2 c2 c2
    cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 c2 cdiv cB cB cxp cres co
    c2 cdiv cB cB cxp cres co wceq wi c2 cB wcel c2 cB wcel c2 cB wcel c2 cB
    wcel c2 cB wcel c2 cB wcel w3a gd-division-witness-not-assoc.two
    gd-division-witness-not-assoc.two gd-division-witness-not-assoc.two c2 cB
    wcel c2 cB wcel c2 cB wcel w3a id mp3an vx cv vy cv vz cv cdiv cB cB cxp
    cres co cdiv cB cB cxp cres co vx cv vy cv cdiv cB cB cxp cres co vz cv
    cdiv cB cB cxp cres co wceq c2 c2 c2 cdiv cB cB cxp cres co cdiv cB cB cxp
    cres co c2 c2 cdiv cB cB cxp cres co c2 cdiv cB cB cxp cres co wceq c2 vy
    cv vz cv cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 vy cv cdiv cB cB
    cxp cres co vz cv cdiv cB cB cxp cres co wceq c2 c2 vz cv cdiv cB cB cxp
    cres co cdiv cB cB cxp cres co c2 c2 cdiv cB cB cxp cres co vz cv cdiv cB
    cB cxp cres co wceq vx vy vz c2 c2 c2 cB cB cB vx cv c2 wceq vx cv vy cv
    vz cv cdiv cB cB cxp cres co cdiv cB cB cxp cres co c2 vy cv vz cv cdiv cB
    cB cxp cres co cdiv cB cB cxp cres co vx cv vy cv cdiv cB cB cxp cres co
    vz cv cdiv cB cB cxp cres co c2 vy cv cdiv cB cB cxp cres co vz cv cdiv cB
    cB cxp cres co vx cv c2 wceq vx cv c2 vy cv vz cv cdiv cB cB cxp cres co
    vy cv vz cv cdiv cB cB cxp cres co cdiv cB cB cxp cres vx cv c2 wceq id vx
    cv c2 wceq vy cv vy cv vz cv vz cv cdiv cB cB cxp cres vx cv c2 wceq vy cv
    eqidd vx cv c2 wceq vz cv eqidd oveq12d oveq12d vx cv c2 wceq vx cv vy cv
    cdiv cB cB cxp cres co c2 vy cv cdiv cB cB cxp cres co vz cv vz cv cdiv cB
    cB cxp cres vx cv c2 wceq vx cv c2 vy cv vy cv cdiv cB cB cxp cres vx cv
    c2 wceq id vx cv c2 wceq vy cv eqidd oveq12d vx cv c2 wceq vz cv eqidd
    oveq12d eqeq12d vy cv c2 wceq c2 vy cv vz cv cdiv cB cB cxp cres co cdiv
    cB cB cxp cres co c2 c2 vz cv cdiv cB cB cxp cres co cdiv cB cB cxp cres
    co c2 vy cv cdiv cB cB cxp cres co vz cv cdiv cB cB cxp cres co c2 c2 cdiv
    cB cB cxp cres co vz cv cdiv cB cB cxp cres co vy cv c2 wceq c2 c2 vy cv
    vz cv cdiv cB cB cxp cres co c2 vz cv cdiv cB cB cxp cres co cdiv cB cB
    cxp cres vy cv c2 wceq c2 eqidd vy cv c2 wceq vy cv c2 vz cv vz cv cdiv cB
    cB cxp cres vy cv c2 wceq id vy cv c2 wceq vz cv eqidd oveq12d oveq12d vy
    cv c2 wceq c2 vy cv cdiv cB cB cxp cres co c2 c2 cdiv cB cB cxp cres co vz
    cv vz cv cdiv cB cB cxp cres vy cv c2 wceq c2 c2 vy cv c2 cdiv cB cB cxp
    cres vy cv c2 wceq c2 eqidd vy cv c2 wceq id oveq12d vy cv c2 wceq vz cv
    eqidd oveq12d eqeq12d vz cv c2 wceq c2 c2 vz cv cdiv cB cB cxp cres co
    cdiv cB cB cxp cres co c2 c2 c2 cdiv cB cB cxp cres co cdiv cB cB cxp cres
    co c2 c2 cdiv cB cB cxp cres co vz cv cdiv cB cB cxp cres co c2 c2 cdiv cB
    cB cxp cres co c2 cdiv cB cB cxp cres co vz cv c2 wceq c2 c2 c2 vz cv cdiv
    cB cB cxp cres co c2 c2 cdiv cB cB cxp cres co cdiv cB cB cxp cres vz cv
    c2 wceq c2 eqidd vz cv c2 wceq c2 c2 vz cv c2 cdiv cB cB cxp cres vz cv c2
    wceq c2 eqidd vz cv c2 wceq id oveq12d oveq12d vz cv c2 wceq c2 c2 cdiv cB
    cB cxp cres co c2 c2 cdiv cB cB cxp cres co vz cv c2 cdiv cB cB cxp cres
    vz cv c2 wceq c2 c2 c2 c2 cdiv cB cB cxp cres vz cv c2 wceq c2 eqidd vz cv
    c2 wceq c2 eqidd oveq12d vz cv c2 wceq id oveq12d eqeq12d rspc3v ax-mp syl
    mto
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-qstar-division-not-assoc $p |- -. GodAssoc ( ( / |` ( ( QQ \ { 0 } ) X. (
    QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    cq cc0 csn cdif c1 cq cc0 csn cdif wcel c1 cq wcel c1 cc0 wne wa c1 cq
    wcel c1 cc0 wne 1q ax-1ne0 pm3.2i c1 cq cc0 eldifsn mpbir c2 cq cc0 csn
    cdif wcel c2 cq wcel c2 cc0 wne wa c2 cq wcel c2 cc0 wne c2 cz wcel c2 cq
    wcel 2z c2 zq ax-mp 2ne0 pm3.2i c2 cq cc0 eldifsn mpbir
    gd-division-witness-not-assoc
  $.
$}
${
  $( GOD1TEXT:9647:10296 A left identity would equal 1 by evaluation at 1, and then fail at 2. $)
  $d x u $.
  $d x B $.
  $d u B $.
  gd-division-witness-no-neutral.one $e |- 1 e. B $.
  gd-division-witness-no-neutral.two $e |- 2 e. B $.
  gd-division-witness-no-neutral.complex $e |- B C_ CC $.
  gd-division-witness-no-neutral $p |- -. E. u e. B GodNeutral ( u , ( / |` (
    B X. B ) ) , B ) $=
    cB vu cv cdiv cB cB cxp cres wgd-neutral wn vu cB wral cB vu cv cdiv cB cB
    cxp cres wgd-neutral vu cB wrex wn cB vu cv cdiv cB cB cxp cres
    wgd-neutral wn vu cB cB vu cv cdiv cB cB cxp cres wgd-neutral c2 c1 c2
    cdiv co wceq c2 c1 c2 cdiv co wne c2 c1 c2 cdiv co wceq wn c1 c2 cdiv co
    c2 clt wbr c2 c1 c2 cdiv co wne c1 c2 cdiv co c1 c2 halfre 1re 2re halflt1
    1lt2 lttrii c1 c2 cdiv co c2 halfre 2re ltnei ax-mp c2 c1 c2 cdiv co df-ne
    mpbi cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv c2 cdiv co c2 c1 c2
    cdiv co cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv c2 cdiv cB cB cxp
    cres co vu cv c2 cdiv co c2 cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv
    c2 cdiv cB cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx
    cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx
    cv wceq wa vx cB wral wa vu cv cB wcel cB vu cv cdiv cB cB cxp cres
    wgd-neutral vu cv cB wcel vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx
    cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB wral wa vx cB vu cv
    cdiv cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel vu cv vx cv cdiv cB
    cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa
    vx cB wral simpl syl c2 cB wcel cB vu cv cdiv cB cB cxp cres wgd-neutral
    gd-division-witness-no-neutral.two a1i ovresd cB vu cv cdiv cB cB cxp cres
    wgd-neutral vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c2 cdiv cB cB cxp cres co c2 wceq cB vu cv cdiv cB cB cxp cres wgd-neutral
    vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp
    cres co vx cv wceq wa vx cB wral vu cv vx cv cdiv cB cB cxp cres co vx cv
    wceq vx cB wral cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu
    cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres
    co vx cv wceq wa vx cB wral wa vu cv vx cv cdiv cB cB cxp cres co vx cv
    wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB wral cB vu cv
    cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv cdiv cB cB cxp
    cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB
    wral wa vx cB vu cv cdiv cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel
    vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp
    cres co vx cv wceq wa vx cB wral simpr syl vu cv vx cv cdiv cB cB cxp cres
    co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vu cv vx cv
    cdiv cB cB cxp cres co vx cv wceq vx cB vu cv vx cv cdiv cB cB cxp cres co
    vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq simpl ralimi syl
    c2 cB wcel vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c2 cdiv cB cB cxp cres co c2 wceq wi gd-division-witness-no-neutral.two vu
    cv vx cv cdiv cB cB cxp cres co vx cv wceq vu cv c2 cdiv cB cB cxp cres co
    c2 wceq vx c2 cB vx cv c2 wceq vu cv vx cv cdiv cB cB cxp cres co vu cv c2
    cdiv cB cB cxp cres co vx cv c2 vx cv c2 vu cv cdiv cB cB cxp cres oveq2
    vx cv c2 wceq id eqeq12d rspcv ax-mp syl eqtr3d cB vu cv cdiv cB cB cxp
    cres wgd-neutral vu cv c1 c2 cdiv cB vu cv cdiv cB cB cxp cres wgd-neutral
    vu cv c1 cdiv co vu cv c1 cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv
    cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv cc wcel cB vu
    cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv cdiv cB cB
    cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx
    cB wral wa vu cv cB wcel cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB
    wcel vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB
    cxp cres co vx cv wceq wa vx cB wral wa vx cB vu cv cdiv cB cB cxp cres
    df-gd-neutral biimpi vu cv cB wcel vu cv vx cv cdiv cB cB cxp cres co vx
    cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB wral simpl
    syl cB cc vu cv gd-division-witness-no-neutral.complex sseli syl div1d cB
    vu cv cdiv cB cB cxp cres wgd-neutral vu cv c1 cdiv cB cB cxp cres co vu
    cv c1 cdiv co c1 cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv c1 cdiv cB
    cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv cdiv cB
    cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa
    vx cB wral wa vu cv cB wcel cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv
    cB wcel vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB
    cB cxp cres co vx cv wceq wa vx cB wral wa vx cB vu cv cdiv cB cB cxp cres
    df-gd-neutral biimpi vu cv cB wcel vu cv vx cv cdiv cB cB cxp cres co vx
    cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB wral simpl
    syl c1 cB wcel cB vu cv cdiv cB cB cxp cres wgd-neutral
    gd-division-witness-no-neutral.one a1i ovresd cB vu cv cdiv cB cB cxp cres
    wgd-neutral vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c1 cdiv cB cB cxp cres co c1 wceq cB vu cv cdiv cB cB cxp cres wgd-neutral
    vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp
    cres co vx cv wceq wa vx cB wral vu cv vx cv cdiv cB cB cxp cres co vx cv
    wceq vx cB wral cB vu cv cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu
    cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres
    co vx cv wceq wa vx cB wral wa vu cv vx cv cdiv cB cB cxp cres co vx cv
    wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB wral cB vu cv
    cdiv cB cB cxp cres wgd-neutral vu cv cB wcel vu cv vx cv cdiv cB cB cxp
    cres co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vx cB
    wral wa vx cB vu cv cdiv cB cB cxp cres df-gd-neutral biimpi vu cv cB wcel
    vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cv vu cv cdiv cB cB cxp
    cres co vx cv wceq wa vx cB wral simpr syl vu cv vx cv cdiv cB cB cxp cres
    co vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq wa vu cv vx cv
    cdiv cB cB cxp cres co vx cv wceq vx cB vu cv vx cv cdiv cB cB cxp cres co
    vx cv wceq vx cv vu cv cdiv cB cB cxp cres co vx cv wceq simpl ralimi syl
    c1 cB wcel vu cv vx cv cdiv cB cB cxp cres co vx cv wceq vx cB wral vu cv
    c1 cdiv cB cB cxp cres co c1 wceq wi gd-division-witness-no-neutral.one vu
    cv vx cv cdiv cB cB cxp cres co vx cv wceq vu cv c1 cdiv cB cB cxp cres co
    c1 wceq vx c1 cB vx cv c1 wceq vu cv vx cv cdiv cB cB cxp cres co vu cv c1
    cdiv cB cB cxp cres co vx cv c1 vx cv c1 vu cv cdiv cB cB cxp cres oveq2
    vx cv c1 wceq id eqeq12d rspcv ax-mp syl eqtr3d eqtr3d oveq1d eqtr3d mto
    rgenw cB vu cv cdiv cB cB cxp cres wgd-neutral vu cB ralnex mpbi
  $.
$}
${
  $( GOD1TEXT:9647:10296 $)
  gd-qstar-division-no-neutral $p |- -. E. u e. ( QQ \ { 0 } ) GodNeutral ( u
    , ( / |` ( ( QQ \ { 0 } ) X. ( QQ \ { 0 } ) ) ) , ( QQ \ { 0 } ) ) $=
    vu cq cc0 csn cdif c1 cq cc0 csn cdif wcel c1 cq wcel c1 cc0 wne wa c1 cq
    wcel c1 cc0 wne 1q ax-1ne0 pm3.2i c1 cq cc0 eldifsn mpbir c2 cq cc0 csn
    cdif wcel c2 cq wcel c2 cc0 wne wa c2 cq wcel c2 cc0 wne c2 cz wcel c2 cq
    wcel 2z c2 zq ax-mp 2ne0 pm3.2i c2 cq cc0 eldifsn mpbir cq cc0 csn cdif cq
    cc cq cc0 csn difss qsscn sstri gd-division-witness-no-neutral
  $.
$}

${
  $( GOD1TEXT:10297:10656 $)
  $d x y $.
  gd-nn-gcd-law $p |- GodLaw ( ( gcd |` ( NN X. NN ) ) , NN ) $=
    vx vy cn cz cz cgcd nnex nnssz nnssz cz cz cxp cn0 cgcd wf cgcd cz cz cxp
    wfn gcdf cz cz cxp cn0 cgcd ffn ax-mp vx cv vy cv gcdnncl
    gd-square-restriction-law
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y n $.
  gd-lcm-domain $p |- lcm Fn ( ZZ X. ZZ ) $=
    vx vy cz cz vx cv cc0 wceq vy cv cc0 wceq wo cc0 vx cv vn cv cdvds wbr vy
    cv vn cv cdvds wbr wa vn cn crab cr clt cinf cif clcm vx vy vn df-lcm vx
    cv cc0 wceq vy cv cc0 wceq wo cc0 vx cv vn cv cdvds wbr vy cv vn cv cdvds
    wbr wa vn cn crab cr clt cinf cc0 cc 0cn elexi cr vx cv vn cv cdvds wbr vy
    cv vn cv cdvds wbr wa vn cn crab clt ltso infex ifex fnmpoi
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y $.
  gd-nn-lcm-law $p |- GodLaw ( ( lcm |` ( NN X. NN ) ) , NN ) $=
    vx vy cn cz cz clcm nnex nnssz nnssz gd-lcm-domain vx cv cn wcel vy cv cn
    wcel wa vx cv cz wcel vy cv cz wcel wa vx cv cc0 wceq vy cv cc0 wceq wo wn
    wa vx cv vy cv clcm co cn wcel vx cv cn wcel vy cv cn wcel wa vx cv cz
    wcel vy cv cz wcel wa vx cv cc0 wceq vy cv cc0 wceq wo wn vx cv cn wcel vy
    cv cn wcel wa vx cv cz wcel vy cv cz wcel vx cv cn wcel vy cv cn wcel wa
    vx cv cn wcel vx cv cz wcel vx cv cn wcel vy cv cn wcel simpl vx cv nnz
    syl vx cv cn wcel vy cv cn wcel wa vy cv cn wcel vy cv cz wcel vx cv cn
    wcel vy cv cn wcel simpr vy cv nnz syl jca vx cv cn wcel vy cv cn wcel wa
    vx cv cc0 wceq wn vy cv cc0 wceq wn wa vx cv cc0 wceq vy cv cc0 wceq wo wn
    vx cv cn wcel vy cv cn wcel wa vx cv cc0 wceq wn vy cv cc0 wceq wn vx cv
    cn wcel vy cv cn wcel wa vx cv cc0 wne vx cv cc0 wceq wn vx cv cn wcel vy
    cv cn wcel wa vx cv cn wcel vx cv cc0 wne vx cv cn wcel vy cv cn wcel
    simpl vx cv nnne0 syl vx cv cc0 wne vx cv cc0 wceq wn vx cv cc0 df-ne
    biimpi syl vx cv cn wcel vy cv cn wcel wa vy cv cc0 wne vy cv cc0 wceq wn
    vx cv cn wcel vy cv cn wcel wa vy cv cn wcel vy cv cc0 wne vx cv cn wcel
    vy cv cn wcel simpr vy cv nnne0 syl vy cv cc0 wne vy cv cc0 wceq wn vy cv
    cc0 df-ne biimpi syl jca vx cv cc0 wceq vy cv cc0 wceq wo wn vx cv cc0
    wceq wn vy cv cc0 wceq wn wa vx cv cc0 wceq vy cv cc0 wceq ioran biimpri
    syl jca vx cv vy cv lcmn0cl syl gd-square-restriction-law
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y z $.
  gd-nn-gcd-assoc $p |- GodAssoc ( ( gcd |` ( NN X. NN ) ) , NN ) $=
    vx vy vz cn cgcd gd-nn-gcd-law vx cv cn wcel vy cv cn wcel vz cv cn wcel
    w3a vx cv vy cv cgcd co vz cv cgcd co vx cv vy cv vz cv cgcd co cgcd co vx
    cv cn wcel vy cv cn wcel vz cv cn wcel w3a vx cv cz wcel vy cv cz wcel vz
    cv cz wcel w3a vx cv vy cv cgcd co vz cv cgcd co vx cv vy cv vz cv cgcd co
    cgcd co wceq vx cv cn wcel vx cv cz wcel vy cv cn wcel vy cv cz wcel vz cv
    cn wcel vz cv cz wcel vx cv nnz vy cv nnz vz cv nnz 3anim123i vz cv vy cv
    vx cv gcdass syl eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y $.
  gd-nn-gcd-comm $p |- GodComm ( ( gcd |` ( NN X. NN ) ) , NN ) $=
    vx vy cn cgcd vx cv cn wcel vy cv cn wcel wa vx cv cz wcel vy cv cz wcel
    wa vx cv vy cv cgcd co vy cv vx cv cgcd co wceq vx cv cn wcel vx cv cz
    wcel vy cv cn wcel vy cv cz wcel vx cv nnz vy cv nnz anim12i vx cv vy cv
    gcdcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y z $.
  gd-nn-lcm-assoc $p |- GodAssoc ( ( lcm |` ( NN X. NN ) ) , NN ) $=
    vx vy vz cn clcm gd-nn-lcm-law vx cv cn wcel vy cv cn wcel vz cv cn wcel
    w3a vx cv vy cv clcm co vz cv clcm co vx cv vy cv vz cv clcm co clcm co vx
    cv cn wcel vy cv cn wcel vz cv cn wcel w3a vx cv cz wcel vy cv cz wcel vz
    cv cz wcel w3a vx cv vy cv clcm co vz cv clcm co vx cv vy cv vz cv clcm co
    clcm co wceq vx cv cn wcel vx cv cz wcel vy cv cn wcel vy cv cz wcel vz cv
    cn wcel vz cv cz wcel vx cv nnz vy cv nnz vz cv nnz 3anim123i vz cv vy cv
    vx cv lcmass syl eqcomd gd-restriction-assoc
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  $d x y $.
  gd-nn-lcm-comm $p |- GodComm ( ( lcm |` ( NN X. NN ) ) , NN ) $=
    vx vy cn clcm vx cv cn wcel vy cv cn wcel wa vx cv cz wcel vy cv cz wcel
    wa vx cv vy cv clcm co vy cv vx cv clcm co wceq vx cv cn wcel vx cv cz
    wcel vy cv cn wcel vy cv cz wcel vx cv nnz vy cv nnz anim12i vx cv vy cv
    lcmcom syl gd-restriction-comm
  $.
$}
${
  $( GOD1TEXT:10297:10656 $)
  gd-nn-lcm-neutral $p |- GodNeutral ( 1 , ( lcm |` ( NN X. NN ) ) , NN ) $=
    vx cn c1 clcm 1nn vx cv cn wcel c1 vx cv clcm co vx cv c1 clcm co vx cv vx
    cv cn wcel vx cv cz wcel c1 vx cv clcm co vx cv c1 clcm co wceq vx cv nnz
    c1 cz wcel vx cv cz wcel c1 vx cv clcm co vx cv c1 clcm co wceq 1z c1 vx
    cv lcmcom mpan syl vx cv cn wcel vx cv c1 clcm co vx cv cabs cfv vx cv vx
    cv cn wcel vx cv cz wcel vx cv c1 clcm co vx cv cabs cfv wceq vx cv nnz vx
    cv lcm1 syl vx cv cn wcel vx cv crp wcel vx cv cabs cfv vx cv wceq vx cv
    nnrp vx cv rpabsid syl eqtrd eqtrd vx cv cn wcel vx cv c1 clcm co vx cv
    cabs cfv vx cv vx cv cn wcel vx cv cz wcel vx cv c1 clcm co vx cv cabs cfv
    wceq vx cv nnz vx cv lcm1 syl vx cv cn wcel vx cv crp wcel vx cv cabs cfv
    vx cv wceq vx cv nnrp vx cv rpabsid syl eqtrd gd-restriction-neutral
  $.
$}
${
  $( GOD1TEXT:10297:10656 If E is proposed as neutral, gcd(E,E+1) is at most E. $)
  $d x u $.
  gd-nn-gcd-no-neutral $p |- -. E. u e. NN GodNeutral ( u , ( gcd |` ( NN X.
    NN ) ) , NN ) $=
    cn vu cv cgcd cn cn cxp cres wgd-neutral wn vu cn wral cn vu cv cgcd cn cn
    cxp cres wgd-neutral vu cn wrex wn cn vu cv cgcd cn cn cxp cres
    wgd-neutral wn vu cn cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv c1
    caddc co vu cv cle wbr cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv vu
    cv c1 caddc co cgcd co vu cv c1 caddc co vu cv cle cn vu cv cgcd cn cn cxp
    cres wgd-neutral vu cv vu cv c1 caddc co cgcd cn cn cxp cres co vu cv vu
    cv c1 caddc co cgcd co vu cv c1 caddc co cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv vu cv c1 caddc co cgcd cn cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx
    cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral wa vu cv cn wcel
    cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn
    cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa
    vx cn wral wa vx cn vu cv cgcd cn cn cxp cres df-gd-neutral biimpi vu cv
    cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn
    cn cxp cres co vx cv wceq wa vx cn wral simpl syl cn vu cv cgcd cn cn cxp
    cres wgd-neutral vu cv cn wcel vu cv c1 caddc co cn wcel cn vu cv cgcd cn
    cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co
    vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral wa
    vu cv cn wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv
    vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co
    vx cv wceq wa vx cn wral wa vx cn vu cv cgcd cn cn cxp cres df-gd-neutral
    biimpi vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv
    vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral simpl syl vu cv
    peano2nn syl ovresd cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv vx cv
    cgcd cn cn cxp cres co vx cv wceq vx cn wral vu cv vu cv c1 caddc co cgcd
    cn cn cxp cres co vu cv c1 caddc co wceq cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd
    cn cn cxp cres co vx cv wceq wa vx cn wral vu cv vx cv cgcd cn cn cxp cres
    co vx cv wceq vx cn wral cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn
    wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn
    cxp cres co vx cv wceq wa vx cn wral wa vu cv vx cv cgcd cn cn cxp cres co
    vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral cn
    vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn
    cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx
    cn wral wa vx cn vu cv cgcd cn cn cxp cres df-gd-neutral biimpi vu cv cn
    wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn
    cxp cres co vx cv wceq wa vx cn wral simpr syl vu cv vx cv cgcd cn cn cxp
    cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vu cv
    vx cv cgcd cn cn cxp cres co vx cv wceq vx cn vu cv vx cv cgcd cn cn cxp
    cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq simpl
    ralimi syl cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv c1 caddc co cn
    wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cn wral vu cv vu cv
    c1 caddc co cgcd cn cn cxp cres co vu cv c1 caddc co wceq wi cn vu cv cgcd
    cn cn cxp cres wgd-neutral vu cv cn wcel vu cv c1 caddc co cn wcel cn vu
    cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn
    cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx
    cn wral wa vu cv cn wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn
    wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn
    cxp cres co vx cv wceq wa vx cn wral wa vx cn vu cv cgcd cn cn cxp cres
    df-gd-neutral biimpi vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx
    cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral simpl
    syl vu cv peano2nn syl vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vu cv
    vu cv c1 caddc co cgcd cn cn cxp cres co vu cv c1 caddc co wceq vx vu cv
    c1 caddc co cn vx cv vu cv c1 caddc co wceq vu cv vx cv cgcd cn cn cxp
    cres co vu cv vu cv c1 caddc co cgcd cn cn cxp cres co vx cv vu cv c1
    caddc co vx cv vu cv c1 caddc co vu cv cgcd cn cn cxp cres oveq2 vx cv vu
    cv c1 caddc co wceq id eqeq12d rspcv syl mpd eqtr3d cn vu cv cgcd cn cn
    cxp cres wgd-neutral vu cv vu cv c1 caddc co cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx
    cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral wa vu cv cn wcel
    cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn
    cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa
    vx cn wral wa vx cn vu cv cgcd cn cn cxp cres df-gd-neutral biimpi vu cv
    cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn
    cn cxp cres co vx cv wceq wa vx cn wral simpl syl cn vu cv cgcd cn cn cxp
    cres wgd-neutral vu cv c1 caddc co cn wcel vu cv c1 caddc co cz wcel cn vu
    cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv c1 caddc co cn wcel
    cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn
    cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa
    vx cn wral wa vu cv cn wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv
    cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn
    cn cxp cres co vx cv wceq wa vx cn wral wa vx cn vu cv cgcd cn cn cxp cres
    df-gd-neutral biimpi vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx
    cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral simpl
    syl vu cv peano2nn syl vu cv c1 caddc co nnz syl gcdle1d eqbrtrrd cn vu cv
    cgcd cn cn cxp cres wgd-neutral vu cv vu cv c1 caddc co clt wbr vu cv c1
    caddc co vu cv cle wbr wn cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv
    cr wcel vu cv vu cv c1 caddc co clt wbr cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv cn wcel vu cv cr wcel cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx
    cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral wa vu cv cn wcel
    cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn
    cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa
    vx cn wral wa vx cn vu cv cgcd cn cn cxp cres df-gd-neutral biimpi vu cv
    cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn
    cn cxp cres co vx cv wceq wa vx cn wral simpl syl vu cv nnre syl vu cv
    ltp1 syl cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cr wcel vu cv c1
    caddc co cr wcel wa vu cv vu cv c1 caddc co clt wbr vu cv c1 caddc co vu
    cv cle wbr wn wb cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cr wcel vu
    cv c1 caddc co cr wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn
    wcel vu cv cr wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel
    vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp
    cres co vx cv wceq wa vx cn wral wa vu cv cn wcel cn vu cv cgcd cn cn cxp
    cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx cv
    wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral wa vx cn
    vu cv cgcd cn cn cxp cres df-gd-neutral biimpi vu cv cn wcel vu cv vx cv
    cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv
    wceq wa vx cn wral simpl syl vu cv nnre syl cn vu cv cgcd cn cn cxp cres
    wgd-neutral vu cv c1 caddc co cn wcel vu cv c1 caddc co cr wcel cn vu cv
    cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv c1 caddc co cn wcel cn
    vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn wcel vu cv vx cv cgcd cn cn
    cxp cres co vx cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx
    cn wral wa vu cv cn wcel cn vu cv cgcd cn cn cxp cres wgd-neutral vu cv cn
    wcel vu cv vx cv cgcd cn cn cxp cres co vx cv wceq vx cv vu cv cgcd cn cn
    cxp cres co vx cv wceq wa vx cn wral wa vx cn vu cv cgcd cn cn cxp cres
    df-gd-neutral biimpi vu cv cn wcel vu cv vx cv cgcd cn cn cxp cres co vx
    cv wceq vx cv vu cv cgcd cn cn cxp cres co vx cv wceq wa vx cn wral simpl
    syl vu cv peano2nn syl vu cv c1 caddc co nnre syl jca vu cv vu cv c1 caddc
    co ltnle syl mpbid pm2.65i rgenw cn vu cv cgcd cn cn cxp cres wgd-neutral
    vu cn ralnex mpbi
  $.
$}
${
  $( GOD1TEXT:10297:10656 With zero included, gcd does have a neutral element. $)
  gd-nn0-gcd-zero-neutral $p |- GodNeutral ( 0 , ( gcd |` ( NN0 X. NN0 ) ) ,
    NN0 ) $=
    vx cn0 cc0 cgcd 0nn0 vx cv cn0 wcel cc0 vx cv cgcd co vx cv cc0 cgcd co vx
    cv vx cv cn0 wcel vx cv cz wcel cc0 vx cv cgcd co vx cv cc0 cgcd co wceq
    vx cv nn0z cc0 cz wcel vx cv cz wcel cc0 vx cv cgcd co vx cv cc0 cgcd co
    wceq 0z cc0 vx cv gcdcom mpan syl vx cv nn0gcdid0 eqtrd vx cv nn0gcdid0
    gd-restriction-neutral
  $.
$}

${
  $( GOD1TEXT:10657:11001 $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y E $.
  gd-endofunction-compose-value.graph $e |- F = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-compose-value $p |- ( ( A e. ( E ^m E ) /\ C e. ( E ^m E ) )
    -> ( A F C ) = ( A o. C ) ) $=
    cA cE cE cmap co wcel cC cE cE cmap co wcel wa cA cE cE cmap co wcel cC cE
    cE cmap co wcel cA cC ccom cvv wcel w3a cA cC cF co cA cC ccom wceq cA cE
    cE cmap co wcel cC cE cE cmap co wcel wa cA cE cE cmap co wcel cC cE cE
    cmap co wcel cA cC ccom cvv wcel cA cE cE cmap co wcel cC cE cE cmap co
    wcel simpl cA cE cE cmap co wcel cC cE cE cmap co wcel simpr cA cC cE cE
    cmap co cE cE cmap co coexg 3jca vx vy cA cC cE cE cmap co cE cE cmap co
    vx cv vy cv ccom cA cC ccom cF cA vy cv ccom cvv vx cv cA vy cv coeq1 vy
    cv cC cA coeq2 gd-endofunction-compose-value.graph ovmpog syl
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y $.
  $d x y E $.
  gd-endofunction-compose-law.set $e |- E e. _V $.
  gd-endofunction-compose-law.graph $e |- F = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-compose-law $p |- GodLaw ( F , ( E ^m E ) ) $=
    cE cE cmap co cF wgd-law cE cE cmap co cvv wcel cE cE cmap co cE cE cmap
    co cxp cE cE cmap co cF wf wa cE cE cmap co cvv wcel cE cE cmap co cE cE
    cmap co cxp cE cE cmap co cF wf cE cE cmap ovex vx cv vy cv ccom cE cE
    cmap co wcel vy cE cE cmap co wral vx cE cE cmap co wral cE cE cmap co cE
    cE cmap co cxp cE cE cmap co cF wf vx cv vy cv ccom cE cE cmap co wcel vx
    vy cE cE cmap co cE cE cmap co vx cv cE cE cmap co wcel vy cv cE cE cmap
    co wcel wa cE cE vx cv vy cv ccom wf vx cv vy cv ccom cE cE cmap co wcel
    vx cv cE cE cmap co wcel vy cv cE cE cmap co wcel wa cE cE vx cv wf cE cE
    vy cv wf wa cE cE vx cv vy cv ccom wf vx cv cE cE cmap co wcel vy cv cE cE
    cmap co wcel wa cE cE vx cv wf cE cE vy cv wf vx cv cE cE cmap co wcel vy
    cv cE cE cmap co wcel wa vx cv cE cE cmap co wcel cE cE vx cv wf vx cv cE
    cE cmap co wcel vy cv cE cE cmap co wcel simpl vx cv cE cE elmapi syl vx
    cv cE cE cmap co wcel vy cv cE cE cmap co wcel wa vy cv cE cE cmap co wcel
    cE cE vy cv wf vx cv cE cE cmap co wcel vy cv cE cE cmap co wcel simpr vy
    cv cE cE elmapi syl jca cE cE cE vx cv vy cv fco syl vx cv vy cv ccom cE
    cE cmap co wcel cE cE vx cv vy cv ccom wf cE cE vx cv vy cv ccom
    gd-endofunction-compose-law.set gd-endofunction-compose-law.set elmap
    biimpri syl rgen2 vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cE cE
    cmap co cF gd-endofunction-compose-law.graph fmpo mpbi pm3.2i cE cE cmap
    co cF df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:10657:11001 The operation is the graph of ordinary composition. $)
  $d x y $.
  $d x y E $.
  gd-endofunction-composition-is-law.set $e |- E e. _V $.
  gd-endofunction-composition-is-law $p |- GodLaw ( ( x e. ( E ^m E ) , y e. (
    E ^m E ) |-> ( x o. y ) ) , ( E ^m E ) ) $=
    vx vy cE vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    gd-endofunction-composition-is-law.set vx vy cE cE cmap co cE cE cmap co
    vx cv vy cv ccom cmpo eqid gd-endofunction-compose-law
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y a b c $.
  $d x y a b c E $.
  $d a b c F $.
  gd-endofunction-compose-assoc.set $e |- E e. _V $.
  gd-endofunction-compose-assoc.graph $e |- F = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-compose-assoc $p |- GodAssoc ( F , ( E ^m E ) ) $=
    cE cE cmap co cF wgd-assoc va cv vb cv vc cv cF co cF co va cv vb cv cF co
    vc cv cF co wceq vc cE cE cmap co wral vb cE cE cmap co wral va cE cE cmap
    co wral va cv vb cv vc cv cF co cF co va cv vb cv cF co vc cv cF co wceq
    va vb vc cE cE cmap co cE cE cmap co cE cE cmap co va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv vb cv vc
    cv cF co cF co va cv vb cv vc cv ccom ccom va cv vb cv ccom vc cv ccom va
    cv vb cv cF co vc cv cF co va cv cE cE cmap co wcel vb cv cE cE cmap co
    wcel vc cv cE cE cmap co wcel w3a va cv vb cv vc cv cF co cF co va cv vb
    cv vc cv ccom cF co va cv vb cv vc cv ccom ccom va cv cE cE cmap co wcel
    vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a vb cv vc cv cF co vb
    cv vc cv ccom va cv cF va cv cE cE cmap co wcel vb cv cE cE cmap co wcel
    vc cv cE cE cmap co wcel w3a vb cv cE cE cmap co wcel vc cv cE cE cmap co
    wcel wa vb cv vc cv cF co vb cv vc cv ccom wceq va cv cE cE cmap co wcel
    vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a vb cv cE cE cmap co
    wcel vc cv cE cE cmap co wcel va cv cE cE cmap co wcel vb cv cE cE cmap co
    wcel vc cv cE cE cmap co wcel simp2 va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel vc cv cE cE cmap co wcel simp3 jca vx vy vb cv vc cv cE cF
    gd-endofunction-compose-assoc.graph gd-endofunction-compose-value syl
    oveq2d va cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap
    co wcel w3a va cv cE cE cmap co wcel vb cv vc cv ccom cE cE cmap co wcel
    wa va cv vb cv vc cv ccom cF co va cv vb cv vc cv ccom ccom wceq va cv cE
    cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va
    cv cE cE cmap co wcel vb cv vc cv ccom cE cE cmap co wcel va cv cE cE cmap
    co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp1 va cv cE
    cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a vb
    cv vc cv cF co vb cv vc cv ccom cE cE cmap co va cv cE cE cmap co wcel vb
    cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a vb cv cE cE cmap co
    wcel vc cv cE cE cmap co wcel wa vb cv vc cv cF co vb cv vc cv ccom wceq
    va cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel
    w3a vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp2 va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp3 jca
    vx vy vb cv vc cv cE cF gd-endofunction-compose-assoc.graph
    gd-endofunction-compose-value syl va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel vc cv cE cE cmap co wcel w3a vb cv cE cE cmap co wcel vc cv
    cE cE cmap co wcel wa vb cv vc cv cF co cE cE cmap co wcel va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a vb cv
    cE cE cmap co wcel vc cv cE cE cmap co wcel va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel vc cv cE cE cmap co wcel simp2 va cv cE cE cmap co wcel
    vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp3 jca vb cv vc cv cE
    cE cmap co cE cE cmap co cE cE cmap co cF cE cE cmap co cvv wcel cE cE
    cmap co cE cE cmap co cxp cE cE cmap co cF wf cE cE cmap co cF wgd-law cE
    cE cmap co cvv wcel cE cE cmap co cE cE cmap co cxp cE cE cmap co cF wf wa
    vx vy cE cF gd-endofunction-compose-assoc.set
    gd-endofunction-compose-assoc.graph gd-endofunction-compose-law cE cE cmap
    co cF df-gd-law mpbi simpri fovcl syl eqeltrrd jca vx vy va cv vb cv vc cv
    ccom cE cF gd-endofunction-compose-assoc.graph
    gd-endofunction-compose-value syl eqtrd va cv cE cE cmap co wcel vb cv cE
    cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv vb cv ccom vc cv ccom
    va cv vb cv vc cv ccom ccom va cv vb cv ccom vc cv ccom va cv vb cv vc cv
    ccom ccom wceq va cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE
    cE cmap co wcel w3a va cv vb cv vc cv coass a1i eqcomd va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv vb cv cF
    co vc cv cF co va cv vb cv ccom vc cv ccom va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv vb cv cF co vc cv cF
    co va cv vb cv ccom vc cv cF co va cv vb cv ccom vc cv ccom va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv
    vb cv cF co va cv vb cv ccom vc cv cF va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel vc cv cE cE cmap co wcel w3a va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel wa va cv vb cv cF co va cv vb cv ccom wceq va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv
    cE cE cmap co wcel vb cv cE cE cmap co wcel va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel vc cv cE cE cmap co wcel simp1 va cv cE cE cmap co wcel
    vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp2 jca vx vy va cv vb
    cv cE cF gd-endofunction-compose-assoc.graph gd-endofunction-compose-value
    syl oveq1d va cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE
    cmap co wcel w3a va cv vb cv ccom cE cE cmap co wcel vc cv cE cE cmap co
    wcel wa va cv vb cv ccom vc cv cF co va cv vb cv ccom vc cv ccom wceq va
    cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel
    w3a va cv vb cv ccom cE cE cmap co wcel vc cv cE cE cmap co wcel va cv cE
    cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va
    cv vb cv cF co va cv vb cv ccom cE cE cmap co va cv cE cE cmap co wcel vb
    cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel wa va cv vb cv cF co va cv vb cv ccom wceq
    va cv cE cE cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel
    w3a va cv cE cE cmap co wcel vb cv cE cE cmap co wcel va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp1 va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp2 jca
    vx vy va cv vb cv cE cF gd-endofunction-compose-assoc.graph
    gd-endofunction-compose-value syl va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel vc cv cE cE cmap co wcel w3a va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel wa va cv vb cv cF co cE cE cmap co wcel va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel w3a va cv
    cE cE cmap co wcel vb cv cE cE cmap co wcel va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel vc cv cE cE cmap co wcel simp1 va cv cE cE cmap co wcel
    vb cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp2 jca va cv vb cv cE
    cE cmap co cE cE cmap co cE cE cmap co cF cE cE cmap co cvv wcel cE cE
    cmap co cE cE cmap co cxp cE cE cmap co cF wf cE cE cmap co cF wgd-law cE
    cE cmap co cvv wcel cE cE cmap co cE cE cmap co cxp cE cE cmap co cF wf wa
    vx vy cE cF gd-endofunction-compose-assoc.set
    gd-endofunction-compose-assoc.graph gd-endofunction-compose-law cE cE cmap
    co cF df-gd-law mpbi simpri fovcl syl eqeltrrd va cv cE cE cmap co wcel vb
    cv cE cE cmap co wcel vc cv cE cE cmap co wcel simp3 jca vx vy va cv vb cv
    ccom vc cv cE cF gd-endofunction-compose-assoc.graph
    gd-endofunction-compose-value syl eqtrd eqcomd 3eqtrd rgen3 va vb vc cE cE
    cmap co cF df-gd-assoc mpbir
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y a b c $.
  $d x y a b c E $.
  gd-endofunction-composition-is-assoc.set $e |- E e. _V $.
  gd-endofunction-composition-is-assoc $p |- GodAssoc ( ( x e. ( E ^m E ) , y
    e. ( E ^m E ) |-> ( x o. y ) ) , ( E ^m E ) ) $=
    vx vy cE vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    gd-endofunction-composition-is-assoc.set vx vy cE cE cmap co cE cE cmap co
    vx cv vy cv ccom cmpo eqid gd-endofunction-compose-assoc
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  gd-endofunction-identity-is-self-map.set $e |- E e. _V $.
  gd-endofunction-identity-is-self-map $p |- ( _I |` E ) e. ( E ^m E ) $=
    cE cE cid cE cres wf cid cE cres cE cE cmap co wcel cE cE cid cE cres wf1o
    cE cE cid cE cres wf cE f1oi cE cE cid cE cres f1of ax-mp cid cE cres cE
    cE cmap co wcel cE cE cid cE cres wf cE cE cid cE cres
    gd-endofunction-identity-is-self-map.set
    gd-endofunction-identity-is-self-map.set elmap biimpri ax-mp
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y z $.
  $d x y z E $.
  $d z F $.
  gd-endofunction-compose-neutral.set $e |- E e. _V $.
  gd-endofunction-compose-neutral.graph $e |- F = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-compose-neutral $p |- GodNeutral ( ( _I |` E ) , F , ( E ^m
    E ) ) $=
    cE cE cmap co cid cE cres cF wgd-neutral cid cE cres cE cE cmap co wcel
    cid cE cres vz cv cF co vz cv wceq vz cv cid cE cres cF co vz cv wceq wa
    vz cE cE cmap co wral wa cid cE cres cE cE cmap co wcel cid cE cres vz cv
    cF co vz cv wceq vz cv cid cE cres cF co vz cv wceq wa vz cE cE cmap co
    wral cE gd-endofunction-compose-neutral.set
    gd-endofunction-identity-is-self-map cid cE cres vz cv cF co vz cv wceq vz
    cv cid cE cres cF co vz cv wceq wa vz cE cE cmap co vz cv cE cE cmap co
    wcel cid cE cres vz cv cF co vz cv wceq vz cv cid cE cres cF co vz cv wceq
    vz cv cE cE cmap co wcel cid cE cres vz cv cF co cid cE cres vz cv ccom vz
    cv vz cv cE cE cmap co wcel cid cE cres cE cE cmap co wcel vz cv cE cE
    cmap co wcel wa cid cE cres vz cv cF co cid cE cres vz cv ccom wceq vz cv
    cE cE cmap co wcel cid cE cres cE cE cmap co wcel vz cv cE cE cmap co wcel
    cid cE cres cE cE cmap co wcel vz cv cE cE cmap co wcel cE
    gd-endofunction-compose-neutral.set gd-endofunction-identity-is-self-map
    a1i vz cv cE cE cmap co wcel id jca vx vy cid cE cres vz cv cE cF
    gd-endofunction-compose-neutral.graph gd-endofunction-compose-value syl vz
    cv cE cE cmap co wcel cE cE vz cv wf cid cE cres vz cv ccom vz cv wceq vz
    cv cE cE elmapi cE cE vz cv fcoi2 syl eqtrd vz cv cE cE cmap co wcel vz cv
    cid cE cres cF co vz cv cid cE cres ccom vz cv vz cv cE cE cmap co wcel vz
    cv cE cE cmap co wcel cid cE cres cE cE cmap co wcel wa vz cv cid cE cres
    cF co vz cv cid cE cres ccom wceq vz cv cE cE cmap co wcel vz cv cE cE
    cmap co wcel cid cE cres cE cE cmap co wcel vz cv cE cE cmap co wcel id
    cid cE cres cE cE cmap co wcel vz cv cE cE cmap co wcel cE
    gd-endofunction-compose-neutral.set gd-endofunction-identity-is-self-map
    a1i jca vx vy vz cv cid cE cres cE cF
    gd-endofunction-compose-neutral.graph gd-endofunction-compose-value syl vz
    cv cE cE cmap co wcel cE cE vz cv wf vz cv cid cE cres ccom vz cv wceq vz
    cv cE cE elmapi cE cE vz cv fcoi1 syl eqtrd jca rgen pm3.2i vz cE cE cmap
    co cid cE cres cF df-gd-neutral mpbir
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y z $.
  $d x y z E $.
  gd-endofunction-composition-has-identity.set $e |- E e. _V $.
  gd-endofunction-composition-has-identity $p |- GodNeutral ( ( _I |` E ) , (
    x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) , ( E ^m E ) ) $=
    vx vy cE vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    gd-endofunction-composition-has-identity.set vx vy cE cE cmap co cE cE
    cmap co vx cv vy cv ccom cmpo eqid gd-endofunction-compose-neutral
  $.
$}
${
  $( GOD1TEXT:10657:11001 A pair with unequal opposite products refutes commutativity. $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y B $.
  $d x y F $.
  gd-noncommuting-witnesses.a $e |- A e. B $.
  gd-noncommuting-witnesses.b $e |- C e. B $.
  gd-noncommuting-witnesses.unequal $e |- -. ( A F C ) = ( C F A ) $.
  gd-noncommuting-witnesses $p |- -. GodComm ( F , B ) $=
    cB cF wgd-comm cA cC cF co cC cA cF co wceq
    gd-noncommuting-witnesses.unequal cB cF wgd-comm vx cv vy cv cF co vy cv
    vx cv cF co wceq vy cB wral vx cB wral cA cC cF co cC cA cF co wceq cB cF
    wgd-comm vx cv vy cv cF co vy cv vx cv cF co wceq vy cB wral vx cB wral vx
    vy cB cF df-gd-comm biimpi cA cB wcel cC cB wcel wa vx cv vy cv cF co vy
    cv vx cv cF co wceq vy cB wral vx cB wral cA cC cF co cC cA cF co wceq wi
    cA cB wcel cC cB wcel gd-noncommuting-witnesses.a
    gd-noncommuting-witnesses.b pm3.2i vx cv vy cv cF co vy cv vx cv cF co
    wceq cA cC cF co cC cA cF co wceq cA vy cv cF co vy cv cA cF co wceq vx vy
    cA cC cB cB vx cv cA wceq vx cv vy cv cF co cA vy cv cF co vy cv vx cv cF
    co vy cv cA cF co vx cv cA wceq vx cv cA vy cv vy cv cF vx cv cA wceq id
    vx cv cA wceq vy cv eqidd oveq12d vx cv cA wceq vy cv vy cv vx cv cA cF vx
    cv cA wceq vy cv eqidd vx cv cA wceq id oveq12d eqeq12d vy cv cC wceq cA
    vy cv cF co cA cC cF co vy cv cA cF co cC cA cF co vy cv cC wceq cA cA vy
    cv cC cF vy cv cC wceq cA eqidd vy cv cC wceq id oveq12d vy cv cC wceq vy
    cv cC cA cA cF vy cv cC wceq id vy cv cC wceq cA eqidd oveq12d eqeq12d
    rspc2v ax-mp syl mto
  $.
$}
${
  $( GOD1TEXT:10657:11001 $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y E $.
  gd-endofunction-compose-not-comm.set $e |- E e. _V $.
  gd-endofunction-compose-not-comm.graph $e |- F = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-compose-not-comm.a $e |- A e. E $.
  gd-endofunction-compose-not-comm.c $e |- C e. E $.
  gd-endofunction-compose-not-comm.distinct $e |- -. A = C $.
  gd-endofunction-compose-not-comm $p |- -. GodComm ( F , ( E ^m E ) ) $=
    cE cA csn cxp cE cE cmap co cE cC csn cxp cF cE cE cE cA csn cxp wf cE cA
    csn cxp cE cE cmap co wcel cE cA csn cE cA csn cxp wf cA csn cE wss wa cE
    cE cE cA csn cxp wf cE cA csn cE cA csn cxp wf cA csn cE wss cE cA cA cE
    gd-endofunction-compose-not-comm.a elexi fconst cA cE wcel cA csn cE wss
    gd-endofunction-compose-not-comm.a cA cE snssi ax-mp pm3.2i cE cA csn cE
    cE cA csn cxp fss ax-mp cE cA csn cxp cE cE cmap co wcel cE cE cE cA csn
    cxp wf cE cE cE cA csn cxp gd-endofunction-compose-not-comm.set
    gd-endofunction-compose-not-comm.set elmap biimpri ax-mp cE cE cE cC csn
    cxp wf cE cC csn cxp cE cE cmap co wcel cE cC csn cE cC csn cxp wf cC csn
    cE wss wa cE cE cE cC csn cxp wf cE cC csn cE cC csn cxp wf cC csn cE wss
    cE cC cC cE gd-endofunction-compose-not-comm.c elexi fconst cC cE wcel cC
    csn cE wss gd-endofunction-compose-not-comm.c cC cE snssi ax-mp pm3.2i cE
    cC csn cE cE cC csn cxp fss ax-mp cE cC csn cxp cE cE cmap co wcel cE cE
    cE cC csn cxp wf cE cE cE cC csn cxp gd-endofunction-compose-not-comm.set
    gd-endofunction-compose-not-comm.set elmap biimpri ax-mp cE cA csn cxp cE
    cC csn cxp cF co cE cC csn cxp cE cA csn cxp cF co wceq cE cA csn cxp cE
    cC csn cxp wceq cE cA csn cxp cE cC csn cxp wceq cA cC wceq
    gd-endofunction-compose-not-comm.distinct cE cA csn cxp cE cC csn cxp wceq
    cA cE cA csn cxp cfv cA cE cC csn cxp cfv wceq cA cC wceq cA cE cA csn cxp
    cE cC csn cxp fveq1 cA cE cA csn cxp cfv cA cE cC csn cxp cfv wceq cA cC
    wceq cA cE cA csn cxp cfv cA cA cE cC csn cxp cfv cC cA cE wcel cA cE cA
    csn cxp cfv cA wceq gd-endofunction-compose-not-comm.a cE cA cA cA cE
    gd-endofunction-compose-not-comm.a elexi fvconst2 ax-mp cA cE wcel cA cE
    cC csn cxp cfv cC wceq gd-endofunction-compose-not-comm.a cE cC cA cC cE
    gd-endofunction-compose-not-comm.c elexi fvconst2 ax-mp eqeq12i biimpi syl
    mto cE cA csn cxp cE cC csn cxp cF co cE cC csn cxp cE cA csn cxp cF co
    wceq cE cA csn cxp cE cC csn cxp wceq cE cA csn cxp cE cC csn cxp cF co cE
    cA csn cxp cE cC csn cxp cE cA csn cxp cF co cE cC csn cxp cE cA csn cxp
    cE cC csn cxp cF co cE cA csn cxp cE cC csn cxp ccom cE cA csn cxp cE cA
    csn cxp cE cE cmap co wcel cE cC csn cxp cE cE cmap co wcel wa cE cA csn
    cxp cE cC csn cxp cF co cE cA csn cxp cE cC csn cxp ccom wceq cE cA csn
    cxp cE cE cmap co wcel cE cC csn cxp cE cE cmap co wcel cE cE cE cA csn
    cxp wf cE cA csn cxp cE cE cmap co wcel cE cA csn cE cA csn cxp wf cA csn
    cE wss wa cE cE cE cA csn cxp wf cE cA csn cE cA csn cxp wf cA csn cE wss
    cE cA cA cE gd-endofunction-compose-not-comm.a elexi fconst cA cE wcel cA
    csn cE wss gd-endofunction-compose-not-comm.a cA cE snssi ax-mp pm3.2i cE
    cA csn cE cE cA csn cxp fss ax-mp cE cA csn cxp cE cE cmap co wcel cE cE
    cE cA csn cxp wf cE cE cE cA csn cxp gd-endofunction-compose-not-comm.set
    gd-endofunction-compose-not-comm.set elmap biimpri ax-mp cE cE cE cC csn
    cxp wf cE cC csn cxp cE cE cmap co wcel cE cC csn cE cC csn cxp wf cC csn
    cE wss wa cE cE cE cC csn cxp wf cE cC csn cE cC csn cxp wf cC csn cE wss
    cE cC cC cE gd-endofunction-compose-not-comm.c elexi fconst cC cE wcel cC
    csn cE wss gd-endofunction-compose-not-comm.c cC cE snssi ax-mp pm3.2i cE
    cC csn cE cE cC csn cxp fss ax-mp cE cC csn cxp cE cE cmap co wcel cE cE
    cE cC csn cxp wf cE cE cE cC csn cxp gd-endofunction-compose-not-comm.set
    gd-endofunction-compose-not-comm.set elmap biimpri ax-mp pm3.2i vx vy cE
    cA csn cxp cE cC csn cxp cE cF gd-endofunction-compose-not-comm.graph
    gd-endofunction-compose-value ax-mp cE cA csn cE cA csn cxp cE cC csn cxp
    ccom wf cE cA csn cxp cE cC csn cxp ccom cE cA csn cxp wceq cE cA csn cE
    cA csn cxp wf cE cE cE cC csn cxp wf cE cA csn cE cA csn cxp cE cC csn cxp
    ccom wf cE cA cA cE gd-endofunction-compose-not-comm.a elexi fconst cE cC
    csn cE cC csn cxp wf cC csn cE wss wa cE cE cE cC csn cxp wf cE cC csn cE
    cC csn cxp wf cC csn cE wss cE cC cC cE gd-endofunction-compose-not-comm.c
    elexi fconst cC cE wcel cC csn cE wss gd-endofunction-compose-not-comm.c
    cC cE snssi ax-mp pm3.2i cE cC csn cE cE cC csn cxp fss ax-mp cE cE cA csn
    cE cA csn cxp cE cC csn cxp fco mp2an cE cA cE cA csn cxp cE cC csn cxp
    ccom cA cE gd-endofunction-compose-not-comm.a elexi fconst2 mpbi eqtri cE
    cC csn cxp cE cA csn cxp cF co cE cC csn cxp cE cA csn cxp ccom cE cC csn
    cxp cE cC csn cxp cE cE cmap co wcel cE cA csn cxp cE cE cmap co wcel wa
    cE cC csn cxp cE cA csn cxp cF co cE cC csn cxp cE cA csn cxp ccom wceq cE
    cC csn cxp cE cE cmap co wcel cE cA csn cxp cE cE cmap co wcel cE cE cE cC
    csn cxp wf cE cC csn cxp cE cE cmap co wcel cE cC csn cE cC csn cxp wf cC
    csn cE wss wa cE cE cE cC csn cxp wf cE cC csn cE cC csn cxp wf cC csn cE
    wss cE cC cC cE gd-endofunction-compose-not-comm.c elexi fconst cC cE wcel
    cC csn cE wss gd-endofunction-compose-not-comm.c cC cE snssi ax-mp pm3.2i
    cE cC csn cE cE cC csn cxp fss ax-mp cE cC csn cxp cE cE cmap co wcel cE
    cE cE cC csn cxp wf cE cE cE cC csn cxp
    gd-endofunction-compose-not-comm.set gd-endofunction-compose-not-comm.set
    elmap biimpri ax-mp cE cE cE cA csn cxp wf cE cA csn cxp cE cE cmap co
    wcel cE cA csn cE cA csn cxp wf cA csn cE wss wa cE cE cE cA csn cxp wf cE
    cA csn cE cA csn cxp wf cA csn cE wss cE cA cA cE
    gd-endofunction-compose-not-comm.a elexi fconst cA cE wcel cA csn cE wss
    gd-endofunction-compose-not-comm.a cA cE snssi ax-mp pm3.2i cE cA csn cE
    cE cA csn cxp fss ax-mp cE cA csn cxp cE cE cmap co wcel cE cE cE cA csn
    cxp wf cE cE cE cA csn cxp gd-endofunction-compose-not-comm.set
    gd-endofunction-compose-not-comm.set elmap biimpri ax-mp pm3.2i vx vy cE
    cC csn cxp cE cA csn cxp cE cF gd-endofunction-compose-not-comm.graph
    gd-endofunction-compose-value ax-mp cE cC csn cE cC csn cxp cE cA csn cxp
    ccom wf cE cC csn cxp cE cA csn cxp ccom cE cC csn cxp wceq cE cC csn cE
    cC csn cxp wf cE cE cE cA csn cxp wf cE cC csn cE cC csn cxp cE cA csn cxp
    ccom wf cE cC cC cE gd-endofunction-compose-not-comm.c elexi fconst cE cA
    csn cE cA csn cxp wf cA csn cE wss wa cE cE cE cA csn cxp wf cE cA csn cE
    cA csn cxp wf cA csn cE wss cE cA cA cE gd-endofunction-compose-not-comm.a
    elexi fconst cA cE wcel cA csn cE wss gd-endofunction-compose-not-comm.a
    cA cE snssi ax-mp pm3.2i cE cA csn cE cE cA csn cxp fss ax-mp cE cE cC csn
    cE cC csn cxp cE cA csn cxp fco mp2an cE cC cE cC csn cxp cE cA csn cxp
    ccom cC cE gd-endofunction-compose-not-comm.c elexi fconst2 mpbi eqtri
    eqeq12i biimpi mto gd-noncommuting-witnesses
  $.
$}
${
  $( GOD1TEXT:10657:11001 Distinct constant endofunctions compose to different constants in the two orders. $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y E $.
  gd-endofunction-composition-not-commutative.set $e |- E e. _V $.
  gd-endofunction-composition-not-commutative.a $e |- A e. E $.
  gd-endofunction-composition-not-commutative.c $e |- C e. E $.
  gd-endofunction-composition-not-commutative.distinct $e |- -. A = C $.
  gd-endofunction-composition-not-commutative $p |- -. GodComm ( ( x e. ( E ^m
    E ) , y e. ( E ^m E ) |-> ( x o. y ) ) , ( E ^m E ) ) $=
    vx vy cA cC cE vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    gd-endofunction-composition-not-commutative.set vx vy cE cE cmap co cE cE
    cmap co vx cv vy cv ccom cmpo eqid
    gd-endofunction-composition-not-commutative.a
    gd-endofunction-composition-not-commutative.c
    gd-endofunction-composition-not-commutative.distinct
    gd-endofunction-compose-not-comm
  $.
$}
${
  $( GOD1TEXT:10657:11001 Endofunctions on a subset of a singleton all agree. $)
  $d x y a b $.
  $d x y a b E $.
  gd-endofunctions-comm-on-subsingleton.singleton-index $e |- T e. _V $.
  gd-endofunctions-comm-on-subsingleton.singleton-bound $e |- E C_ { T } $.
  gd-endofunctions-comm-on-subsingleton $p |- GodComm ( ( x e. ( E ^m E ) , y
    e. ( E ^m E ) |-> ( x o. y ) ) , ( E ^m E ) ) $=
    cE cE cmap co vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    wgd-comm va cv vb cv vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom
    cmpo co vb cv va cv vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom
    cmpo co wceq vb cE cE cmap co wral va cE cE cmap co wral va cv vb cv vx vy
    cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo co vb cv va cv vx vy cE
    cE cmap co cE cE cmap co vx cv vy cv ccom cmpo co wceq va vb cE cE cmap co
    cE cE cmap co va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa va cv
    vb cv vb cv va cv vx vy cE cE cmap co cE cE cmap co vx cv vy cv ccom cmpo
    va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa va cv cE cT csn cxp
    vb cv va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa cE cT csn va cv
    wf va cv cE cT csn cxp wceq va cv cE cE cmap co wcel vb cv cE cE cmap co
    wcel wa cE cE va cv wf cE cT csn wss wa cE cT csn va cv wf va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel wa cE cE va cv wf cE cT csn wss va
    cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa va cv cE cE cmap co wcel
    cE cE va cv wf va cv cE cE cmap co wcel vb cv cE cE cmap co wcel simpl va
    cv cE cE elmapi syl cE cT csn wss va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel wa gd-endofunctions-comm-on-subsingleton.singleton-bound a1i
    jca cE cE cT csn va cv fss syl cE cT csn va cv wf va cv cE cT csn cxp wceq
    cE cT va cv gd-endofunctions-comm-on-subsingleton.singleton-index fconst2
    biimpi syl va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa cE cT csn
    vb cv wf vb cv cE cT csn cxp wceq va cv cE cE cmap co wcel vb cv cE cE
    cmap co wcel wa cE cE vb cv wf cE cT csn wss wa cE cT csn vb cv wf va cv
    cE cE cmap co wcel vb cv cE cE cmap co wcel wa cE cE vb cv wf cE cT csn
    wss va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa vb cv cE cE cmap
    co wcel cE cE vb cv wf va cv cE cE cmap co wcel vb cv cE cE cmap co wcel
    simpr vb cv cE cE elmapi syl cE cT csn wss va cv cE cE cmap co wcel vb cv
    cE cE cmap co wcel wa
    gd-endofunctions-comm-on-subsingleton.singleton-bound a1i jca cE cE cT csn
    vb cv fss syl cE cT csn vb cv wf vb cv cE cT csn cxp wceq cE cT vb cv
    gd-endofunctions-comm-on-subsingleton.singleton-index fconst2 biimpi syl
    eqtr4d va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa va cv vb cv va
    cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa va cv cE cT csn cxp vb
    cv va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa cE cT csn va cv wf
    va cv cE cT csn cxp wceq va cv cE cE cmap co wcel vb cv cE cE cmap co wcel
    wa cE cE va cv wf cE cT csn wss wa cE cT csn va cv wf va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel wa cE cE va cv wf cE cT csn wss va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel wa va cv cE cE cmap co wcel cE cE va
    cv wf va cv cE cE cmap co wcel vb cv cE cE cmap co wcel simpl va cv cE cE
    elmapi syl cE cT csn wss va cv cE cE cmap co wcel vb cv cE cE cmap co wcel
    wa gd-endofunctions-comm-on-subsingleton.singleton-bound a1i jca cE cE cT
    csn va cv fss syl cE cT csn va cv wf va cv cE cT csn cxp wceq cE cT va cv
    gd-endofunctions-comm-on-subsingleton.singleton-index fconst2 biimpi syl
    va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa cE cT csn vb cv wf vb
    cv cE cT csn cxp wceq va cv cE cE cmap co wcel vb cv cE cE cmap co wcel wa
    cE cE vb cv wf cE cT csn wss wa cE cT csn vb cv wf va cv cE cE cmap co
    wcel vb cv cE cE cmap co wcel wa cE cE vb cv wf cE cT csn wss va cv cE cE
    cmap co wcel vb cv cE cE cmap co wcel wa vb cv cE cE cmap co wcel cE cE vb
    cv wf va cv cE cE cmap co wcel vb cv cE cE cmap co wcel simpr vb cv cE cE
    elmapi syl cE cT csn wss va cv cE cE cmap co wcel vb cv cE cE cmap co wcel
    wa gd-endofunctions-comm-on-subsingleton.singleton-bound a1i jca cE cE cT
    csn vb cv fss syl cE cT csn vb cv wf vb cv cE cT csn cxp wceq cE cT vb cv
    gd-endofunctions-comm-on-subsingleton.singleton-index fconst2 biimpi syl
    eqtr4d eqcomd oveq12d rgen2 va vb cE cE cmap co vx vy cE cE cmap co cE cE
    cmap co vx cv vy cv ccom cmpo df-gd-comm mpbir
  $.
$}

${
  $( GOD1TEXT:11002:11388 $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y E $.
  gd-powerset-union-value $p |- ( ( A e. ~P E /\ C e. ~P E ) -> ( A ( x e. ~P
    E , y e. ~P E |-> ( x u. y ) ) C ) = ( A u. C ) ) $=
    cA cE cpw wcel cC cE cpw wcel wa cA cE cpw wcel cC cE cpw wcel cA cC cun
    cvv wcel w3a cA cC vx vy cE cpw cE cpw vx cv vy cv cun cmpo co cA cC cun
    wceq cA cE cpw wcel cC cE cpw wcel wa cA cE cpw wcel cC cE cpw wcel cA cC
    cun cvv wcel cA cE cpw wcel cC cE cpw wcel simpl cA cE cpw wcel cC cE cpw
    wcel simpr cA cC cE cpw cE cpw unexg 3jca vx vy cA cC cE cpw cE cpw vx cv
    vy cv cun cA cC cun vx vy cE cpw cE cpw vx cv vy cv cun cmpo cA vy cv cun
    cvv vx cv cA vy cv uneq1 vy cv cC cA uneq2 vx vy cE cpw cE cpw vx cv vy cv
    cun cmpo eqid ovmpog syl
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y $.
  $d x y E $.
  gd-powerset-union-law.set $e |- E e. _V $.
  gd-powerset-union-law $p |- GodLaw ( ( x e. ~P E , y e. ~P E |-> ( x u. y )
    ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo wgd-law cE cpw cvv wcel cE
    cpw cE cpw cxp cE cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo wf wa cE
    cpw cvv wcel cE cpw cE cpw cxp cE cpw vx vy cE cpw cE cpw vx cv vy cv cun
    cmpo wf cE gd-powerset-union-law.set pwex vx cv vy cv cun cE cpw wcel vy
    cE cpw wral vx cE cpw wral cE cpw cE cpw cxp cE cpw vx vy cE cpw cE cpw vx
    cv vy cv cun cmpo wf vx cv vy cv cun cE cpw wcel vx vy cE cpw cE cpw vx cv
    cE cpw wcel vy cv cE cpw wcel wa vx cv cE cpw wcel vy cv cE cpw wcel wa vx
    cv vy cv cun cE cpw wcel vx cv cE cpw wcel vy cv cE cpw wcel wa vx cv cE
    cpw wcel vy cv cE cpw wcel vx cv cE cpw wcel vy cv cE cpw wcel simpl vx cv
    cE cpw wcel vy cv cE cpw wcel simpr jca vx cv vy cv cE pwuncl syl rgen2 vx
    vy cE cpw cE cpw vx cv vy cv cun cE cpw vx vy cE cpw cE cpw vx cv vy cv
    cun cmpo vx vy cE cpw cE cpw vx cv vy cv cun cmpo eqid fmpo mpbi pm3.2i cE
    cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a b c $.
  $d x y a b c E $.
  gd-powerset-union-assoc $p |- GodAssoc ( ( x e. ~P E , y e. ~P E |-> ( x u.
    y ) ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo wgd-assoc va cv vb cv vc
    cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vx vy cE cpw cE cpw vx cv
    vy cv cun cmpo co va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co
    vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co wceq vc cE cpw wral vb
    cE cpw wral va cE cpw wral va cv vb cv vc cv vx vy cE cpw cE cpw vx cv vy
    cv cun cmpo co vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv vb cv vx
    vy cE cpw cE cpw vx cv vy cv cun cmpo co vc cv vx vy cE cpw cE cpw vx cv
    vy cv cun cmpo co wceq va vb vc cE cpw cE cpw cE cpw va cv cE cpw wcel vb
    cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv vc cv vx vy cE cpw cE cpw
    vx cv vy cv cun cmpo co vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv
    vb cv vc cv cun cun va cv vb cv cun vc cv cun va cv vb cv vx vy cE cpw cE
    cpw vx cv vy cv cun cmpo co vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo
    co va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv
    vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vx vy cE cpw cE cpw vx
    cv vy cv cun cmpo co va cv vb cv vc cv cun vx vy cE cpw cE cpw vx cv vy cv
    cun cmpo co va cv vb cv vc cv cun cun va cv cE cpw wcel vb cv cE cpw wcel
    vc cv cE cpw wcel w3a vb cv vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo
    co vb cv vc cv cun va cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo va cv cE
    cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a vb cv cE cpw wcel vc cv
    cE cpw wcel wa vb cv vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vb
    cv vc cv cun wceq va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    w3a vb cv cE cpw wcel vc cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw
    wcel vc cv cE cpw wcel simp2 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE
    cpw wcel simp3 jca vx vy vb cv vc cv cE gd-powerset-union-value syl oveq2d
    va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv cE cpw
    wcel vb cv vc cv cun cE cpw wcel wa va cv vb cv vc cv cun vx vy cE cpw cE
    cpw vx cv vy cv cun cmpo co va cv vb cv vc cv cun cun wceq va cv cE cpw
    wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv cE cpw wcel vb cv vc cv
    cun cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    simp1 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a vb cv cE
    cpw wcel vc cv cE cpw wcel wa vb cv vc cv cun cE cpw wcel va cv cE cpw
    wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a vb cv cE cpw wcel vc cv cE
    cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp2 va cv
    cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp3 jca vb cv vc cv cE
    pwuncl syl jca vx vy va cv vb cv vc cv cun cE gd-powerset-union-value syl
    eqtrd va cv vb cv vc cv cun cun va cv vb cv cun vc cv cun wceq va cv cE
    cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv cun vc cv cun
    va cv vb cv vc cv cun cun va cv vb cv vc cv unass eqcomi a1i va cv cE cpw
    wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv vx vy cE cpw cE
    cpw vx cv vy cv cun cmpo co vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo
    co va cv vb cv cun vc cv cun va cv cE cpw wcel vb cv cE cpw wcel vc cv cE
    cpw wcel w3a va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vc cv
    vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv vb cv cun vc cv vx vy cE
    cpw cE cpw vx cv vy cv cun cmpo co va cv vb cv cun vc cv cun va cv cE cpw
    wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv vx vy cE cpw cE
    cpw vx cv vy cv cun cmpo co va cv vb cv cun vc cv vx vy cE cpw cE cpw vx
    cv vy cv cun cmpo va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    w3a va cv cE cpw wcel vb cv cE cpw wcel wa va cv vb cv vx vy cE cpw cE cpw
    vx cv vy cv cun cmpo co va cv vb cv cun wceq va cv cE cpw wcel vb cv cE
    cpw wcel vc cv cE cpw wcel w3a va cv cE cpw wcel vb cv cE cpw wcel va cv
    cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp1 va cv cE cpw wcel vb
    cv cE cpw wcel vc cv cE cpw wcel simp2 jca vx vy va cv vb cv cE
    gd-powerset-union-value syl oveq1d va cv cE cpw wcel vb cv cE cpw wcel vc
    cv cE cpw wcel w3a va cv vb cv cun cE cpw wcel vc cv cE cpw wcel wa va cv
    vb cv cun vc cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv vb cv
    cun vc cv cun wceq va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    w3a va cv vb cv cun cE cpw wcel vc cv cE cpw wcel va cv cE cpw wcel vb cv
    cE cpw wcel vc cv cE cpw wcel w3a va cv cE cpw wcel vb cv cE cpw wcel wa
    va cv vb cv cun cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv cE
    cpw wcel w3a va cv cE cpw wcel vb cv cE cpw wcel va cv cE cpw wcel vb cv
    cE cpw wcel vc cv cE cpw wcel simp1 va cv cE cpw wcel vb cv cE cpw wcel vc
    cv cE cpw wcel simp2 jca va cv vb cv cE pwuncl syl va cv cE cpw wcel vb cv
    cE cpw wcel vc cv cE cpw wcel simp3 jca vx vy va cv vb cv cun vc cv cE
    gd-powerset-union-value syl eqtrd eqcomd 3eqtrd rgen3 va vb vc cE cpw vx
    vy cE cpw cE cpw vx cv vy cv cun cmpo df-gd-assoc mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a b $.
  $d x y a b E $.
  gd-powerset-union-comm $p |- GodComm ( ( x e. ~P E , y e. ~P E |-> ( x u. y
    ) ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo wgd-comm va cv vb cv vx vy
    cE cpw cE cpw vx cv vy cv cun cmpo co vb cv va cv vx vy cE cpw cE cpw vx
    cv vy cv cun cmpo co wceq vb cE cpw wral va cE cpw wral va cv vb cv vx vy
    cE cpw cE cpw vx cv vy cv cun cmpo co vb cv va cv vx vy cE cpw cE cpw vx
    cv vy cv cun cmpo co wceq va vb cE cpw cE cpw va cv cE cpw wcel vb cv cE
    cpw wcel wa va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv
    vb cv cun vb cv va cv cun vb cv va cv vx vy cE cpw cE cpw vx cv vy cv cun
    cmpo co va cv cE cpw wcel vb cv cE cpw wcel wa va cv cE cpw wcel vb cv cE
    cpw wcel wa va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv
    vb cv cun wceq va cv cE cpw wcel vb cv cE cpw wcel wa va cv cE cpw wcel vb
    cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel simpl va cv cE cpw wcel
    vb cv cE cpw wcel simpr jca vx vy va cv vb cv cE gd-powerset-union-value
    syl va cv vb cv cun vb cv va cv cun wceq va cv cE cpw wcel vb cv cE cpw
    wcel wa va cv vb cv uncom a1i va cv cE cpw wcel vb cv cE cpw wcel wa vb cv
    va cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vb cv va cv cun va cv cE
    cpw wcel vb cv cE cpw wcel wa vb cv cE cpw wcel va cv cE cpw wcel wa vb cv
    va cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co vb cv va cv cun wceq va
    cv cE cpw wcel vb cv cE cpw wcel wa vb cv cE cpw wcel va cv cE cpw wcel va
    cv cE cpw wcel vb cv cE cpw wcel simpr va cv cE cpw wcel vb cv cE cpw wcel
    simpl jca vx vy vb cv va cv cE gd-powerset-union-value syl eqcomd 3eqtrd
    rgen2 va vb cE cpw vx vy cE cpw cE cpw vx cv vy cv cun cmpo df-gd-comm
    mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a $.
  $d x y a E $.
  gd-powerset-union-neutral $p |- GodNeutral ( (/) , ( x e. ~P E , y e. ~P E
    |-> ( x u. y ) ) , ~P E ) $=
    cE cpw c0 vx vy cE cpw cE cpw vx cv vy cv cun cmpo wgd-neutral c0 cE cpw
    wcel c0 va cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv wceq va cv
    c0 vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv wceq wa va cE cpw
    wral wa c0 cE cpw wcel c0 va cv vx vy cE cpw cE cpw vx cv vy cv cun cmpo
    co va cv wceq va cv c0 vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv
    wceq wa va cE cpw wral cE 0elpw c0 va cv vx vy cE cpw cE cpw vx cv vy cv
    cun cmpo co va cv wceq va cv c0 vx vy cE cpw cE cpw vx cv vy cv cun cmpo
    co va cv wceq wa va cE cpw va cv cE cpw wcel c0 va cv vx vy cE cpw cE cpw
    vx cv vy cv cun cmpo co va cv wceq va cv c0 vx vy cE cpw cE cpw vx cv vy
    cv cun cmpo co va cv wceq va cv cE cpw wcel c0 va cv vx vy cE cpw cE cpw
    vx cv vy cv cun cmpo co c0 va cv cun va cv va cv cE cpw wcel c0 cE cpw
    wcel va cv cE cpw wcel wa c0 va cv vx vy cE cpw cE cpw vx cv vy cv cun
    cmpo co c0 va cv cun wceq va cv cE cpw wcel c0 cE cpw wcel va cv cE cpw
    wcel c0 cE cpw wcel va cv cE cpw wcel cE 0elpw a1i va cv cE cpw wcel id
    jca vx vy c0 va cv cE gd-powerset-union-value syl va cv cE cpw wcel c0 va
    cv cun va cv c0 cun va cv c0 va cv cun va cv c0 cun wceq va cv cE cpw wcel
    c0 va cv uncom a1i va cv c0 cun va cv wceq va cv cE cpw wcel va cv un0 a1i
    eqtrd eqtrd va cv cE cpw wcel va cv c0 vx vy cE cpw cE cpw vx cv vy cv cun
    cmpo co va cv c0 cun va cv va cv cE cpw wcel va cv cE cpw wcel c0 cE cpw
    wcel wa va cv c0 vx vy cE cpw cE cpw vx cv vy cv cun cmpo co va cv c0 cun
    wceq va cv cE cpw wcel va cv cE cpw wcel c0 cE cpw wcel va cv cE cpw wcel
    id c0 cE cpw wcel va cv cE cpw wcel cE 0elpw a1i jca vx vy va cv c0 cE
    gd-powerset-union-value syl va cv c0 cun va cv wceq va cv cE cpw wcel va
    cv un0 a1i eqtrd jca rgen pm3.2i va cE cpw c0 vx vy cE cpw cE cpw vx cv vy
    cv cun cmpo df-gd-neutral mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y $.
  $d x y A $.
  $d x y C $.
  $d x y E $.
  gd-powerset-intersection-value $p |- ( ( A e. ~P E /\ C e. ~P E ) -> ( A ( x
    e. ~P E , y e. ~P E |-> ( x i^i y ) ) C ) = ( A i^i C ) ) $=
    cA cE cpw wcel cC cE cpw wcel wa cA cE cpw wcel cC cE cpw wcel cA cC cin
    cvv wcel w3a cA cC vx vy cE cpw cE cpw vx cv vy cv cin cmpo co cA cC cin
    wceq cA cE cpw wcel cC cE cpw wcel wa cA cE cpw wcel cC cE cpw wcel cA cC
    cin cvv wcel cA cE cpw wcel cC cE cpw wcel simpl cA cE cpw wcel cC cE cpw
    wcel simpr cA cE cpw wcel cC cE cpw wcel wa cA cE cpw wcel cA cC cin cvv
    wcel cA cE cpw wcel cC cE cpw wcel simpl cA cC cE cpw inex1g syl 3jca vx
    vy cA cC cE cpw cE cpw vx cv vy cv cin cA cC cin vx vy cE cpw cE cpw vx cv
    vy cv cin cmpo cA vy cv cin cvv vx cv cA vy cv ineq1 vy cv cC cA ineq2 vx
    vy cE cpw cE cpw vx cv vy cv cin cmpo eqid ovmpog syl
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y $.
  $d x y E $.
  gd-powerset-intersection-law.set $e |- E e. _V $.
  gd-powerset-intersection-law $p |- GodLaw ( ( x e. ~P E , y e. ~P E |-> ( x
    i^i y ) ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cin cmpo wgd-law cE cpw cvv wcel cE
    cpw cE cpw cxp cE cpw vx vy cE cpw cE cpw vx cv vy cv cin cmpo wf wa cE
    cpw cvv wcel cE cpw cE cpw cxp cE cpw vx vy cE cpw cE cpw vx cv vy cv cin
    cmpo wf cE gd-powerset-intersection-law.set pwex vx cv vy cv cin cE cpw
    wcel vy cE cpw wral vx cE cpw wral cE cpw cE cpw cxp cE cpw vx vy cE cpw
    cE cpw vx cv vy cv cin cmpo wf vx cv vy cv cin cE cpw wcel vx vy cE cpw cE
    cpw vx cv cE cpw wcel vy cv cE cpw wcel wa vx cv vy cv cE vx cv cE cpw
    wcel vy cv cE cpw wcel simpl elpwincl1 rgen2 vx vy cE cpw cE cpw vx cv vy
    cv cin cE cpw vx vy cE cpw cE cpw vx cv vy cv cin cmpo vx vy cE cpw cE cpw
    vx cv vy cv cin cmpo eqid fmpo mpbi pm3.2i cE cpw vx vy cE cpw cE cpw vx
    cv vy cv cin cmpo df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a b c $.
  $d x y a b c E $.
  gd-powerset-intersection-assoc $p |- GodAssoc ( ( x e. ~P E , y e. ~P E |->
    ( x i^i y ) ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cin cmpo wgd-assoc va cv vb cv vc
    cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co vx vy cE cpw cE cpw vx cv
    vy cv cin cmpo co va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co
    vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co wceq vc cE cpw wral vb
    cE cpw wral va cE cpw wral va cv vb cv vc cv vx vy cE cpw cE cpw vx cv vy
    cv cin cmpo co vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv vb cv vx
    vy cE cpw cE cpw vx cv vy cv cin cmpo co vc cv vx vy cE cpw cE cpw vx cv
    vy cv cin cmpo co wceq va vb vc cE cpw cE cpw cE cpw va cv cE cpw wcel vb
    cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv vc cv vx vy cE cpw cE cpw
    vx cv vy cv cin cmpo co vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv
    vb cv vc cv cin cin va cv vb cv cin vc cv cin va cv vb cv vx vy cE cpw cE
    cpw vx cv vy cv cin cmpo co vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo
    co va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv
    vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co vx vy cE cpw cE cpw vx
    cv vy cv cin cmpo co va cv vb cv vc cv cin vx vy cE cpw cE cpw vx cv vy cv
    cin cmpo co va cv vb cv vc cv cin cin va cv cE cpw wcel vb cv cE cpw wcel
    vc cv cE cpw wcel w3a vb cv vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo
    co vb cv vc cv cin va cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo va cv cE
    cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a vb cv cE cpw wcel vc cv
    cE cpw wcel wa vb cv vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co vb
    cv vc cv cin wceq va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    w3a vb cv cE cpw wcel vc cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw
    wcel vc cv cE cpw wcel simp2 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE
    cpw wcel simp3 jca vx vy vb cv vc cv cE gd-powerset-intersection-value syl
    oveq2d va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv cE
    cpw wcel vb cv vc cv cin cE cpw wcel wa va cv vb cv vc cv cin vx vy cE cpw
    cE cpw vx cv vy cv cin cmpo co va cv vb cv vc cv cin cin wceq va cv cE cpw
    wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv cE cpw wcel vb cv vc cv
    cin cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    simp1 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a vb cv vc
    cv cE va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp2
    elpwincl1 jca vx vy va cv vb cv vc cv cin cE
    gd-powerset-intersection-value syl eqtrd va cv vb cv vc cv cin cin va cv
    vb cv cin vc cv cin wceq va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw
    wcel w3a va cv vb cv cin vc cv cin va cv vb cv vc cv cin cin va cv vb cv
    vc cv inass eqcomi a1i va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw
    wcel w3a va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co vc cv vx
    vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv vb cv cin vc cv cin va cv
    cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv vx vy cE
    cpw cE cpw vx cv vy cv cin cmpo co vc cv vx vy cE cpw cE cpw vx cv vy cv
    cin cmpo co va cv vb cv cin vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo
    co va cv vb cv cin vc cv cin va cv cE cpw wcel vb cv cE cpw wcel vc cv cE
    cpw wcel w3a va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv
    vb cv cin vc cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo va cv cE cpw wcel
    vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv cE cpw wcel vb cv cE cpw
    wcel wa va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv vb
    cv cin wceq va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va
    cv cE cpw wcel vb cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv
    cE cpw wcel simp1 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel
    simp2 jca vx vy va cv vb cv cE gd-powerset-intersection-value syl oveq1d
    va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv cin
    cE cpw wcel vc cv cE cpw wcel wa va cv vb cv cin vc cv vx vy cE cpw cE cpw
    vx cv vy cv cin cmpo co va cv vb cv cin vc cv cin wceq va cv cE cpw wcel
    vb cv cE cpw wcel vc cv cE cpw wcel w3a va cv vb cv cin cE cpw wcel vc cv
    cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel w3a va
    cv vb cv cE va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp1
    elpwincl1 va cv cE cpw wcel vb cv cE cpw wcel vc cv cE cpw wcel simp3 jca
    vx vy va cv vb cv cin vc cv cE gd-powerset-intersection-value syl eqtrd
    eqcomd 3eqtrd rgen3 va vb vc cE cpw vx vy cE cpw cE cpw vx cv vy cv cin
    cmpo df-gd-assoc mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a b $.
  $d x y a b E $.
  gd-powerset-intersection-comm $p |- GodComm ( ( x e. ~P E , y e. ~P E |-> (
    x i^i y ) ) , ~P E ) $=
    cE cpw vx vy cE cpw cE cpw vx cv vy cv cin cmpo wgd-comm va cv vb cv vx vy
    cE cpw cE cpw vx cv vy cv cin cmpo co vb cv va cv vx vy cE cpw cE cpw vx
    cv vy cv cin cmpo co wceq vb cE cpw wral va cE cpw wral va cv vb cv vx vy
    cE cpw cE cpw vx cv vy cv cin cmpo co vb cv va cv vx vy cE cpw cE cpw vx
    cv vy cv cin cmpo co wceq va vb cE cpw cE cpw va cv cE cpw wcel vb cv cE
    cpw wcel wa va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv
    vb cv cin vb cv va cv cin vb cv va cv vx vy cE cpw cE cpw vx cv vy cv cin
    cmpo co va cv cE cpw wcel vb cv cE cpw wcel wa va cv cE cpw wcel vb cv cE
    cpw wcel wa va cv vb cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv
    vb cv cin wceq va cv cE cpw wcel vb cv cE cpw wcel wa va cv cE cpw wcel vb
    cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel simpl va cv cE cpw wcel
    vb cv cE cpw wcel simpr jca vx vy va cv vb cv cE
    gd-powerset-intersection-value syl va cv vb cv cin vb cv va cv cin wceq va
    cv cE cpw wcel vb cv cE cpw wcel wa va cv vb cv incom a1i va cv cE cpw
    wcel vb cv cE cpw wcel wa vb cv va cv vx vy cE cpw cE cpw vx cv vy cv cin
    cmpo co vb cv va cv cin va cv cE cpw wcel vb cv cE cpw wcel wa vb cv cE
    cpw wcel va cv cE cpw wcel wa vb cv va cv vx vy cE cpw cE cpw vx cv vy cv
    cin cmpo co vb cv va cv cin wceq va cv cE cpw wcel vb cv cE cpw wcel wa vb
    cv cE cpw wcel va cv cE cpw wcel va cv cE cpw wcel vb cv cE cpw wcel simpr
    va cv cE cpw wcel vb cv cE cpw wcel simpl jca vx vy vb cv va cv cE
    gd-powerset-intersection-value syl eqcomd 3eqtrd rgen2 va vb cE cpw vx vy
    cE cpw cE cpw vx cv vy cv cin cmpo df-gd-comm mpbir
  $.
$}
${
  $( GOD1TEXT:11002:11388 $)
  $d x y a $.
  $d x y a E $.
  gd-powerset-intersection-neutral.set $e |- E e. _V $.
  gd-powerset-intersection-neutral $p |- GodNeutral ( E , ( x e. ~P E , y e.
    ~P E |-> ( x i^i y ) ) , ~P E ) $=
    cE cpw cE vx vy cE cpw cE cpw vx cv vy cv cin cmpo wgd-neutral cE cE cpw
    wcel cE va cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv wceq va cv
    cE vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv wceq wa va cE cpw
    wral wa cE cE cpw wcel cE va cv vx vy cE cpw cE cpw vx cv vy cv cin cmpo
    co va cv wceq va cv cE vx vy cE cpw cE cpw vx cv vy cv cin cmpo co va cv
    wceq wa va cE cpw wral cE cE cpw wcel cE cE wss cE ssid cE cE
    gd-powerset-intersection-neutral.set elpw mpbir cE va cv vx vy cE cpw cE
    cpw vx cv vy cv cin cmpo co va cv wceq va cv cE vx vy cE cpw cE cpw vx cv
    vy cv cin cmpo co va cv wceq wa va cE cpw va cv cE cpw wcel cE va cv vx vy
    cE cpw cE cpw vx cv vy cv cin cmpo co va cv wceq va cv cE vx vy cE cpw cE
    cpw vx cv vy cv cin cmpo co va cv wceq va cv cE cpw wcel cE va cv vx vy cE
    cpw cE cpw vx cv vy cv cin cmpo co cE va cv cin va cv va cv cE cpw wcel cE
    cE cpw wcel va cv cE cpw wcel wa cE va cv vx vy cE cpw cE cpw vx cv vy cv
    cin cmpo co cE va cv cin wceq va cv cE cpw wcel cE cE cpw wcel va cv cE
    cpw wcel cE cE cpw wcel va cv cE cpw wcel cE cE cpw wcel cE cE wss cE ssid
    cE cE gd-powerset-intersection-neutral.set elpw mpbir a1i va cv cE cpw
    wcel id jca vx vy cE va cv cE gd-powerset-intersection-value syl va cv cE
    cpw wcel cE va cv cin va cv cE cin va cv cE va cv cin va cv cE cin wceq va
    cv cE cpw wcel cE va cv incom a1i va cv cE cpw wcel va cv cE wss va cv cE
    cin va cv wceq va cv cE elpwi va cv cE wss va cv cE cin va cv wceq va cv
    cE dfss2 biimpi syl eqtrd eqtrd va cv cE cpw wcel va cv cE vx vy cE cpw cE
    cpw vx cv vy cv cin cmpo co va cv cE cin va cv va cv cE cpw wcel va cv cE
    cpw wcel cE cE cpw wcel wa va cv cE vx vy cE cpw cE cpw vx cv vy cv cin
    cmpo co va cv cE cin wceq va cv cE cpw wcel va cv cE cpw wcel cE cE cpw
    wcel va cv cE cpw wcel id cE cE cpw wcel va cv cE cpw wcel cE cE cpw wcel
    cE cE wss cE ssid cE cE gd-powerset-intersection-neutral.set elpw mpbir
    a1i jca vx vy va cv cE cE gd-powerset-intersection-value syl va cv cE cpw
    wcel va cv cE wss va cv cE cin va cv wceq va cv cE elpwi va cv cE wss va
    cv cE cin va cv wceq va cv cE dfss2 biimpi syl eqtrd jca rgen pm3.2i va cE
    cpw cE vx vy cE cpw cE cpw vx cv vy cv cin cmpo df-gd-neutral mpbir
  $.
$}

${
  $( GOD1TEXT:11389:11757 The real coordinate vectors are closed under the native cross product. $)
  $d u v k $.
  gd-cross-product-law $p |- GodLaw ( crossp , ( RR ^m ( 1 ... 3 ) ) ) $=
    cr c1 c3 cfz co cmap co ccrossp wgd-law cr c1 c3 cfz co cmap co cvv wcel
    cr c1 c3 cfz co cmap co cr c1 c3 cfz co cmap co cxp cr c1 c3 cfz co cmap
    co ccrossp wf wa cr c1 c3 cfz co cmap co cvv wcel cr c1 c3 cfz co cmap co
    cr c1 c3 cfz co cmap co cxp cr c1 c3 cfz co cmap co ccrossp wf cr c1 c3
    cfz co cmap ovex vk c1 c3 cfz co vk cv c1 wceq c2 vu cv cfv c3 vv cv cfv
    cmul co c3 vu cv cfv c2 vv cv cfv cmul co cmin co vk cv c2 wceq c3 vu cv
    cfv c1 vv cv cfv cmul co c1 vu cv cfv c3 vv cv cfv cmul co cmin co c1 vu
    cv cfv c2 vv cv cfv cmul co c2 vu cv cfv c1 vv cv cfv cmul co cmin co cif
    cif cmpt cr c1 c3 cfz co cmap co wcel vv cr c1 c3 cfz co cmap co wral vu
    cr c1 c3 cfz co cmap co wral cr c1 c3 cfz co cmap co cr c1 c3 cfz co cmap
    co cxp cr c1 c3 cfz co cmap co ccrossp wf vk c1 c3 cfz co vk cv c1 wceq c2
    vu cv cfv c3 vv cv cfv cmul co c3 vu cv cfv c2 vv cv cfv cmul co cmin co
    vk cv c2 wceq c3 vu cv cfv c1 vv cv cfv cmul co c1 vu cv cfv c3 vv cv cfv
    cmul co cmin co c1 vu cv cfv c2 vv cv cfv cmul co c2 vu cv cfv c1 vv cv
    cfv cmul co cmin co cif cif cmpt cr c1 c3 cfz co cmap co wcel vu vv cr c1
    c3 cfz co cmap co cr c1 c3 cfz co cmap co vu cv cr c1 c3 cfz co cmap co
    wcel vv cv cr c1 c3 cfz co cmap co wcel wa vu cv vv cv ccrossp co vk c1 c3
    cfz co vk cv c1 wceq c2 vu cv cfv c3 vv cv cfv cmul co c3 vu cv cfv c2 vv
    cv cfv cmul co cmin co vk cv c2 wceq c3 vu cv cfv c1 vv cv cfv cmul co c1
    vu cv cfv c3 vv cv cfv cmul co cmin co c1 vu cv cfv c2 vv cv cfv cmul co
    c2 vu cv cfv c1 vv cv cfv cmul co cmin co cif cif cmpt cr c1 c3 cfz co
    cmap co vu cv vv cv vk crosspval vu cv cr c1 c3 cfz co cmap co wcel vv cv
    cr c1 c3 cfz co cmap co wcel wa vu cv vv cv vu cv cr c1 c3 cfz co cmap co
    wcel vv cv cr c1 c3 cfz co cmap co wcel simpl vu cv cr c1 c3 cfz co cmap
    co wcel vv cv cr c1 c3 cfz co cmap co wcel simpr crosspcld eqeltrrd rgen2
    vu vv cr c1 c3 cfz co cmap co cr c1 c3 cfz co cmap co vk c1 c3 cfz co vk
    cv c1 wceq c2 vu cv cfv c3 vv cv cfv cmul co c3 vu cv cfv c2 vv cv cfv
    cmul co cmin co vk cv c2 wceq c3 vu cv cfv c1 vv cv cfv cmul co c1 vu cv
    cfv c3 vv cv cfv cmul co cmin co c1 vu cv cfv c2 vv cv cfv cmul co c2 vu
    cv cfv c1 vv cv cfv cmul co cmin co cif cif cmpt cr c1 c3 cfz co cmap co
    ccrossp vv vu vk df-crossp fmpo mpbi pm3.2i cr c1 c3 cfz co cmap co
    ccrossp df-gd-law mpbir
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-one $p |- ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 ) ) e. (
    RR ^m ( 1 ... 3 ) ) $=
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel
    c1 c3 cfz co cr vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt wf vk cv c1
    wceq c1 cc0 cif cr wcel vk c1 c3 cfz co wral c1 c3 cfz co cr vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt wf vk cv c1 wceq c1 cc0 cif cr wcel vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cr 1re 0re ifcli rgenw vk c1 c3 cfz co cr
    vk cv c1 wceq c1 cc0 cif vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt eqid fmpt mpbi cr c1 c3 cfz co
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt reex c1 c3 cfz ovex elmap
    mpbir
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-one-coordinate-1 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1
    , 0 ) ) ` 1 ) = 1 $=
    c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 c1 wceq c1 cc0 cif
    c1 c1 c1 c3 cfz co wcel c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    cfv c1 c1 wceq c1 cc0 cif wceq 1elfz13 vk c1 vk cv c1 wceq c1 cc0 cif c1
    c1 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk cv c1 wceq vk cv c1 wceq c1 c1 wceq c1 cc0 vk cv c1 wceq vk cv c1
    c1 vk cv c1 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt eqid vk cv c1 wceq c1 cc0 cif cr vk cv c1 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c1 c1 wceq c1 cc0 c1 eqid iftruei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-one-coordinate-2 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1
    , 0 ) ) ` 2 ) = 0 $=
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 c1 wceq c1 cc0 cif
    cc0 c2 c1 c3 cfz co wcel c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    cfv c2 c1 wceq c1 cc0 cif wceq 2elfz13 vk c2 vk cv c1 wceq c1 cc0 cif c2
    c1 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk cv c2 wceq vk cv c1 wceq c2 c1 wceq c1 cc0 vk cv c2 wceq vk cv c2
    c1 vk cv c2 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt eqid vk cv c1 wceq c1 cc0 cif cr vk cv c1 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c2 c1 wceq c1 cc0 c2 c1 wne c2 c1 wceq wn c1 c2
    1ne2 necomi c2 c1 df-ne mpbi iffalsei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-one-coordinate-3 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1
    , 0 ) ) ` 3 ) = 0 $=
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3 c1 wceq c1 cc0 cif
    cc0 c3 c1 c3 cfz co wcel c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    cfv c3 c1 wceq c1 cc0 cif wceq 3elfz13 vk c3 vk cv c1 wceq c1 cc0 cif c3
    c1 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk cv c3 wceq vk cv c1 wceq c3 c1 wceq c1 cc0 vk cv c3 wceq vk cv c3
    c1 vk cv c3 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt eqid vk cv c1 wceq c1 cc0 cif cr vk cv c1 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c3 c1 wceq c1 cc0 c3 c1 wne c3 c1 wceq wn c1 c3
    1ne3 necomi c3 c1 df-ne mpbi iffalsei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-two $p |- ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1 , 0 ) ) e. (
    RR ^m ( 1 ... 3 ) ) $=
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel
    c1 c3 cfz co cr vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt wf vk cv c2
    wceq c1 cc0 cif cr wcel vk c1 c3 cfz co wral c1 c3 cfz co cr vk c1 c3 cfz
    co vk cv c2 wceq c1 cc0 cif cmpt wf vk cv c2 wceq c1 cc0 cif cr wcel vk c1
    c3 cfz co vk cv c2 wceq c1 cc0 cr 1re 0re ifcli rgenw vk c1 c3 cfz co cr
    vk cv c2 wceq c1 cc0 cif vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk
    c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt eqid fmpt mpbi cr c1 c3 cfz co
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt reex c1 c3 cfz ovex elmap
    mpbir
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-two-coordinate-1 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1
    , 0 ) ) ` 1 ) = 0 $=
    c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 c2 wceq c1 cc0 cif
    cc0 c1 c1 c3 cfz co wcel c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    cfv c1 c2 wceq c1 cc0 cif wceq 1elfz13 vk c1 vk cv c2 wceq c1 cc0 cif c1
    c2 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt vk cv c1 wceq vk cv c2 wceq c1 c2 wceq c1 cc0 vk cv c1 wceq vk cv c1
    c2 vk cv c1 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt eqid vk cv c2 wceq c1 cc0 cif cr vk cv c2 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c1 c2 wceq c1 cc0 c1 c2 wne c1 c2 wceq wn 1ne2
    c1 c2 df-ne mpbi iffalsei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-two-coordinate-2 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1
    , 0 ) ) ` 2 ) = 1 $=
    c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c2 c2 wceq c1 cc0 cif
    c1 c2 c1 c3 cfz co wcel c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    cfv c2 c2 wceq c1 cc0 cif wceq 2elfz13 vk c2 vk cv c2 wceq c1 cc0 cif c2
    c2 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt vk cv c2 wceq vk cv c2 wceq c2 c2 wceq c1 cc0 vk cv c2 wceq vk cv c2
    c2 vk cv c2 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt eqid vk cv c2 wceq c1 cc0 cif cr vk cv c2 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c2 c2 wceq c1 cc0 c2 eqid iftruei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-axis-two-coordinate-3 $p |- ( ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1
    , 0 ) ) ` 3 ) = 0 $=
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c3 c2 wceq c1 cc0 cif
    cc0 c3 c1 c3 cfz co wcel c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    cfv c3 c2 wceq c1 cc0 cif wceq 3elfz13 vk c3 vk cv c2 wceq c1 cc0 cif c3
    c2 wceq c1 cc0 cif c1 c3 cfz co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt vk cv c3 wceq vk cv c2 wceq c3 c2 wceq c1 cc0 vk cv c3 wceq vk cv c3
    c2 vk cv c3 wceq id eqeq1d ifbid vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt eqid vk cv c2 wceq c1 cc0 cif cr vk cv c2 wceq c1 cc0 cr 1re 0re
    ifcli elexi fvmpt3i ax-mp c3 c2 wceq c1 cc0 c3 c2 wne c3 c2 wceq wn c2 c3
    2ne3 necomi c3 c2 df-ne mpbi iffalsei eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-forward-third $p |- ( ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 ,
    1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1 , 0 ) ) ) ` 3 ) = 1
    $=
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt ccrossp co cfv c1 cc0 cmin co c1 c3 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co c1 cc0 cmin co wtru c3 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co wceq tru wtru vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru
    vk gd-cross-axis-one a1i vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cr
    c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-two a1i crosspv3d ax-mp c1
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt cfv cmul co c1 c2 vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul
    co cc0 cmin c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1
    c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co c1 c1 cmul co c1 c1 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 c2 vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt cfv c1 cmul vk gd-cross-axis-one-coordinate-1 vk
    gd-cross-axis-two-coordinate-2 oveq12i c1 ax-1cn mulridi eqtri c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt cfv cmul co cc0 cc0 cmul co cc0 c2 vk c1 c3 cfz co vk cv
    c1 wceq c1 cc0 cif cmpt cfv cc0 c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0
    cif cmpt cfv cc0 cmul vk gd-cross-axis-one-coordinate-2 vk
    gd-cross-axis-two-coordinate-1 oveq12i cc0 0cn mul02i eqtri oveq12i eqtri
    1m0e1 eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-reverse-third $p |- ( ( ( k e. ( 1 ... 3 ) |-> if ( k = 2 ,
    1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 ) ) ) ` 3 ) = (
    0 - 1 ) $=
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c2 wceq c1
    cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul
    co c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cmin co cc0 c1 cmin co wtru c3
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c2 wceq c1
    cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul
    co c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cmin co wceq tru wtru vk c1 c3
    cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cr c1 c3 cfz co
    cmap co wcel wtru vk gd-cross-axis-two a1i vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-one a1i
    crosspv3d ax-mp c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c2 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 c2 vk c1 c3 cfz
    co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt cfv cmul co c1 cmin c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0
    cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co
    cc0 cc0 cmul co cc0 c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv
    cc0 c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-axis-two-coordinate-1 vk gd-cross-axis-one-coordinate-2 oveq12i
    cc0 0cn mul02i eqtri c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv
    c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c1 c1 cmul co
    c1 c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 c1 vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 cmul vk
    gd-cross-axis-two-coordinate-2 vk gd-cross-axis-one-coordinate-1 oveq12i
    c1 ax-1cn mulridi eqtri oveq12i eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-forward-first $p |- ( ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 ,
    1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1 , 0 ) ) ) ` 1 ) = 0
    $=
    c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt ccrossp co cfv cc0 cc0 cmin co cc0 c1 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co cc0 cc0 cmin co wtru c1 vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co wceq tru wtru vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru
    vk gd-cross-axis-one a1i vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cr
    c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-two a1i crosspv1d ax-mp c2
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3 vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt cfv cmul co cc0 c3 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv
    cmul co cc0 cmin c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co cc0 cc0 cmul co
    cc0 c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 c3 vk c1 c3
    cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-axis-one-coordinate-2 vk gd-cross-axis-two-coordinate-3 oveq12i
    cc0 0cn mul02i eqtri c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co cc0 c1 cmul
    co cc0 c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 c2 vk c1
    c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv c1 cmul vk
    gd-cross-axis-one-coordinate-3 vk gd-cross-axis-two-coordinate-2 oveq12i
    c1 ax-1cn mul02i eqtri oveq12i eqtri 0m0e0 eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-square-first $p |- ( ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 ,
    1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 ) ) ) ` 1 ) = 0
    $=
    c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co cfv cc0 cc0 cmin co cc0 c1 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co cc0 cc0 cmin co wtru c1 vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co wceq tru wtru vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru
    vk gd-cross-axis-one a1i vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr
    c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-one a1i crosspv1d ax-mp c2
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3 vk c1 c3 cfz co vk cv
    c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 c3 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    cmul co cc0 cmin c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 cc0 cmul co
    cc0 c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-axis-one-coordinate-2 vk gd-cross-axis-one-coordinate-3 oveq12i
    cc0 0cn mul02i eqtri c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 cc0 cmul
    co cc0 c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 c2 vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-axis-one-coordinate-3 vk gd-cross-axis-one-coordinate-2 oveq12i
    cc0 0cn mul02i eqtri oveq12i eqtri 0m0e0 eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-square-third $p |- ( ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 ,
    1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 ) ) ) ` 3 ) = 0
    $=
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co cfv cc0 cc0 cmin co cc0 c3 vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co cc0 cc0 cmin co wtru c3 vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv cmul co cmin co wceq tru wtru vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru
    vk gd-cross-axis-one a1i vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr
    c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-one a1i crosspv3d ax-mp c1
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2 vk c1 c3 cfz co vk cv
    c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 c2 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    cmul co cc0 cmin c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c2
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co c1 cc0 cmul co
    cc0 c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 c2 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-axis-one-coordinate-1 vk gd-cross-axis-one-coordinate-2 oveq12i
    c1 ax-1cn mul01i eqtri c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cmul co cc0 c1
    cmul co cc0 c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv cc0 c1 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 cmul vk
    gd-cross-axis-one-coordinate-2 vk gd-cross-axis-one-coordinate-1 oveq12i
    c1 ax-1cn mul02i eqtri oveq12i eqtri 0m0e0 eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-right-associated-second $p |- ( ( ( k e. ( 1 ... 3 ) |-> if
    ( k = 1 , 1 , 0 ) ) crossp ( ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 ) )
    crossp ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1 , 0 ) ) ) ) ` 2 ) = ( 0 - 1 )
    $=
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp
    co ccrossp co cfv c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt ccrossp co cfv cmul co c1 vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt cfv c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv cmul co cmin
    co cc0 c1 cmin co wtru c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq
    c1 cc0 cif cmpt ccrossp co ccrossp co cfv c3 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv cmul co c1 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co
    cfv cmul co cmin co wceq tru wtru vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt cr c1 c3 cfz co cmap co wcel wtru vk gd-cross-axis-one a1i vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1
    cc0 cif cmpt ccrossp co cr c1 c3 cfz co cmap co wcel wtru vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co vk c1 c3 cfz co vk
    cv c2 wceq c1 cc0 cif cmpt ccrossp gd-cross-product-law vk
    gd-cross-axis-one vk gd-cross-axis-two gd-lawcl a1i crosspv2d ax-mp c3 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp
    co cfv cmul co cc0 c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c3
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt ccrossp co cfv cmul co c1 cmin c3 vk c1 c3 cfz co vk
    cv c1 wceq c1 cc0 cif cmpt cfv c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv cmul co
    cc0 cc0 cmul co cc0 c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    cc0 c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt ccrossp co cfv cc0 cmul vk
    gd-cross-axis-one-coordinate-3 vk gd-cross-witness-forward-first oveq12i
    cc0 0cn mul02i eqtri c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv
    c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt ccrossp co cfv cmul co c1 c1 cmul co c1 c1 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt cfv c1 c3 vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp
    co cfv c1 cmul vk gd-cross-axis-one-coordinate-1 vk
    gd-cross-witness-forward-third oveq12i c1 ax-1cn mulridi eqtri oveq12i
    eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  gd-cross-witness-left-associated-second $p |- ( ( ( ( k e. ( 1 ... 3 ) |->
    if ( k = 1 , 1 , 0 ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 1 , 1 , 0 )
    ) ) crossp ( k e. ( 1 ... 3 ) |-> if ( k = 2 , 1 , 0 ) ) ) ` 2 ) = 0 $=
    c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co cfv cc0 cc0 cmin co cc0 c2 vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv c3 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    cfv cmul co c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv c3 vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt cfv cmul co cmin co cc0 cc0 cmin co wtru c2 vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    ccrossp co cfv c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv c1 vk c1 c3 cfz co vk
    cv c2 wceq c1 cc0 cif cmpt cfv cmul co c1 vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co cmin co wceq
    tru wtru vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk
    cv c1 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0
    cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk
    cv c1 wceq c1 cc0 cif cmpt ccrossp co cr c1 c3 cfz co cmap co wcel wtru vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp gd-cross-product-law vk
    gd-cross-axis-one vk gd-cross-axis-one gd-lawcl a1i vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co wcel wtru vk
    gd-cross-axis-two a1i crosspv2d ax-mp c3 vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv
    c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co cc0 c1 vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt ccrossp co cfv c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt cfv cmul co cc0 cmin c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv c1 vk c1 c3
    cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cmul co cc0 cc0 cmul co cc0 c3 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt ccrossp co cfv cc0 c1 vk c1 c3 cfz co vk cv c2 wceq c1 cc0
    cif cmpt cfv cc0 cmul vk gd-cross-witness-square-third vk
    gd-cross-axis-two-coordinate-1 oveq12i cc0 0cn mul02i eqtri c1 vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt ccrossp co cfv c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    cfv cmul co cc0 cc0 cmul co cc0 c1 vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv cc0
    c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt cfv cc0 cmul vk
    gd-cross-witness-square-first vk gd-cross-axis-two-coordinate-3 oveq12i
    cc0 0cn mul02i eqtri oveq12i eqtri 0m0e0 eqtri
  $.
$}
${
  $( GOD1TEXT:11389:11757 The opposite products have different third coordinates. $)
  gd-cross-product-not-commutative $p |- -. GodComm ( crossp , ( RR ^m ( 1 ...
    3 ) ) ) $=
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co vk
    c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp vk gd-cross-axis-one vk
    gd-cross-axis-two vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3
    cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp
    co wceq c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co
    vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv c3 vk c1 c3 cfz co vk cv c2
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp
    co cfv wceq c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz
    co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv c3 vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt
    ccrossp co cfv wceq c1 cc0 c1 cmin co wceq
    gd-one-differs-from-zero-minus-one c3 vk c1 c3 cfz co vk cv c1 wceq c1 cc0
    cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv c3
    vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co cfv wceq c1 cc0 c1 cmin co wceq c3 vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1
    cc0 cif cmpt ccrossp co cfv c1 c3 vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co cfv cc0 c1
    cmin co vk gd-cross-witness-forward-third vk
    gd-cross-witness-reverse-third eqeq12i biimpi mto c3 vk c1 c3 cfz co vk cv
    c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt vk c1 c3 cfz co
    vk cv c1 wceq c1 cc0 cif cmpt ccrossp co fveq1 mto
    gd-noncommuting-witnesses
  $.
$}
${
  $( GOD1TEXT:11389:11757 $)
  $d x y z $.
  $d x y z A $.
  $d x y z C $.
  $d x y z B $.
  $d x y z F $.
  gd-nonassociative-repeat-witness.a $e |- A e. B $.
  gd-nonassociative-repeat-witness.c $e |- C e. B $.
  gd-nonassociative-repeat-witness.unequal $e |- -. ( A F ( A F C ) ) = ( ( A F A ) F C ) $.
  gd-nonassociative-repeat-witness $p |- -. GodAssoc ( F , B ) $=
    cB cF wgd-assoc cA cA cC cF co cF co cA cA cF co cC cF co wceq
    gd-nonassociative-repeat-witness.unequal cB cF wgd-assoc vx cv vy cv vz cv
    cF co cF co vx cv vy cv cF co vz cv cF co wceq vz cB wral vy cB wral vx cB
    wral cA cA cC cF co cF co cA cA cF co cC cF co wceq cB cF wgd-assoc vx cv
    vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co wceq vz cB wral vy
    cB wral vx cB wral vx vy vz cB cF df-gd-assoc biimpi cA cB wcel cA cB wcel
    cC cB wcel w3a vx cv vy cv vz cv cF co cF co vx cv vy cv cF co vz cv cF co
    wceq vz cB wral vy cB wral vx cB wral cA cA cC cF co cF co cA cA cF co cC
    cF co wceq wi cA cB wcel cA cB wcel cC cB wcel cA cB wcel cA cB wcel cC cB
    wcel w3a gd-nonassociative-repeat-witness.a
    gd-nonassociative-repeat-witness.a gd-nonassociative-repeat-witness.c cA
    cB wcel cA cB wcel cC cB wcel w3a id mp3an vx cv vy cv vz cv cF co cF co
    vx cv vy cv cF co vz cv cF co wceq cA cA cC cF co cF co cA cA cF co cC cF
    co wceq cA vy cv vz cv cF co cF co cA vy cv cF co vz cv cF co wceq cA cA
    vz cv cF co cF co cA cA cF co vz cv cF co wceq vx vy vz cA cA cC cB cB cB
    vx cv cA wceq vx cv vy cv vz cv cF co cF co cA vy cv vz cv cF co cF co vx
    cv vy cv cF co vz cv cF co cA vy cv cF co vz cv cF co vx cv cA wceq vx cv
    cA vy cv vz cv cF co vy cv vz cv cF co cF vx cv cA wceq id vx cv cA wceq
    vy cv vy cv vz cv vz cv cF vx cv cA wceq vy cv eqidd vx cv cA wceq vz cv
    eqidd oveq12d oveq12d vx cv cA wceq vx cv vy cv cF co cA vy cv cF co vz cv
    vz cv cF vx cv cA wceq vx cv cA vy cv vy cv cF vx cv cA wceq id vx cv cA
    wceq vy cv eqidd oveq12d vx cv cA wceq vz cv eqidd oveq12d eqeq12d vy cv
    cA wceq cA vy cv vz cv cF co cF co cA cA vz cv cF co cF co cA vy cv cF co
    vz cv cF co cA cA cF co vz cv cF co vy cv cA wceq cA cA vy cv vz cv cF co
    cA vz cv cF co cF vy cv cA wceq cA eqidd vy cv cA wceq vy cv cA vz cv vz
    cv cF vy cv cA wceq id vy cv cA wceq vz cv eqidd oveq12d oveq12d vy cv cA
    wceq cA vy cv cF co cA cA cF co vz cv vz cv cF vy cv cA wceq cA cA vy cv
    cA cF vy cv cA wceq cA eqidd vy cv cA wceq id oveq12d vy cv cA wceq vz cv
    eqidd oveq12d eqeq12d vz cv cC wceq cA cA vz cv cF co cF co cA cA cC cF co
    cF co cA cA cF co vz cv cF co cA cA cF co cC cF co vz cv cC wceq cA cA cA
    vz cv cF co cA cC cF co cF vz cv cC wceq cA eqidd vz cv cC wceq cA cA vz
    cv cC cF vz cv cC wceq cA eqidd vz cv cC wceq id oveq12d oveq12d vz cv cC
    wceq cA cA cF co cA cA cF co vz cv cC cF vz cv cC wceq cA cA cA cA cF vz
    cv cC wceq cA eqidd vz cv cC wceq cA eqidd oveq12d vz cv cC wceq id
    oveq12d eqeq12d rspc3v ax-mp syl mto
  $.
$}
${
  $( GOD1TEXT:11389:11757 The two associations have different second coordinates. $)
  gd-cross-product-not-associative $p |- -. GodAssoc ( crossp , ( RR ^m ( 1
    ... 3 ) ) ) $=
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt cr c1 c3 cfz co cmap co vk
    c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp vk gd-cross-axis-one vk
    gd-cross-axis-two vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3
    cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0
    cif cmpt ccrossp co ccrossp co vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz
    co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co wceq c2 vk c1 c3 cfz co vk cv
    c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk
    c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co ccrossp co cfv c2 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt
    ccrossp co cfv wceq c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1
    cc0 cif cmpt ccrossp co ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1
    cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co vk
    c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv wceq cc0 c1 cmin
    co cc0 wceq cc0 c1 cmin co cc0 wne cc0 c1 cmin co cc0 wceq wn c1 cneg cc0
    c1 cmin co cc0 c1 df-neg neg1ne0 eqnetrri cc0 c1 cmin co cc0 df-ne mpbi c2
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp
    co ccrossp co cfv c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1
    c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv
    c2 wceq c1 cc0 cif cmpt ccrossp co cfv wceq cc0 c1 cmin co cc0 wceq c2 vk
    c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq
    c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co
    ccrossp co cfv cc0 c1 cmin co c2 vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz
    co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co cfv cc0 vk
    gd-cross-witness-right-associated-second vk
    gd-cross-witness-left-associated-second eqeq12i biimpi mto c2 vk c1 c3 cfz
    co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif
    cmpt vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif cmpt ccrossp co ccrossp co
    vk c1 c3 cfz co vk cv c1 wceq c1 cc0 cif cmpt vk c1 c3 cfz co vk cv c1
    wceq c1 cc0 cif cmpt ccrossp co vk c1 c3 cfz co vk cv c2 wceq c1 cc0 cif
    cmpt ccrossp co fveq1 mto gd-nonassociative-repeat-witness
  $.
$}

${
  $( GOD1TEXT:12359:13132 A nonzero rational has the reflection 1 divided by itself. $)
  gd-q-reciprocal-reflection $p |- ( ( A e. QQ /\ A =/= 0 ) -> GodInv ( ( 1 /
    A ) , A , 1 , ( x. |` ( QQ X. QQ ) ) , QQ ) ) $=
    cA cq wcel cA cc0 wne wa cA cq c1 cA cdiv co c1 cmul cq cq cxp cres
    wgd-leftinv cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-rightinv wa cA
    cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-inv cA cq wcel cA cc0 wne wa
    cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-leftinv cA cq c1 cA cdiv co
    c1 cmul cq cq cxp cres wgd-rightinv cA cq wcel cA cc0 wne wa c1 cA cdiv co
    cq wcel c1 cA cdiv co cA cmul cq cq cxp cres co c1 wceq wa cA cq c1 cA
    cdiv co c1 cmul cq cq cxp cres wgd-leftinv cA cq wcel cA cc0 wne wa c1 cA
    cdiv co cq wcel c1 cA cdiv co cA cmul cq cq cxp cres co c1 wceq cA qreccl
    cA cq wcel cA cc0 wne wa c1 cA cdiv co cA cmul cq cq cxp cres co c1 cA
    cdiv co cA cmul co c1 cA cq wcel cA cc0 wne wa c1 cA cdiv co cA cmul cq cA
    qreccl cA cq wcel cA cc0 wne simpl ovresd cA cq wcel cA cc0 wne wa c1 cA
    c1 cc wcel cA cq wcel cA cc0 wne wa ax-1cn a1i cA cq wcel cA cc0 wne wa cA
    cq wcel cA cc wcel cA cq wcel cA cc0 wne simpl cA qcn syl cA cq wcel cA
    cc0 wne simpr divcan1d eqtrd jca cA cq c1 cA cdiv co c1 cmul cq cq cxp
    cres wgd-leftinv c1 cA cdiv co cq wcel c1 cA cdiv co cA cmul cq cq cxp
    cres co c1 wceq wa cA cq c1 cA cdiv co c1 cmul cq cq cxp cres
    df-gd-leftinv biimpri syl cA cq wcel cA cc0 wne wa c1 cA cdiv co cq wcel
    cA c1 cA cdiv co cmul cq cq cxp cres co c1 wceq wa cA cq c1 cA cdiv co c1
    cmul cq cq cxp cres wgd-rightinv cA cq wcel cA cc0 wne wa c1 cA cdiv co cq
    wcel cA c1 cA cdiv co cmul cq cq cxp cres co c1 wceq cA qreccl cA cq wcel
    cA cc0 wne wa cA c1 cA cdiv co cmul cq cq cxp cres co cA c1 cA cdiv co
    cmul co c1 cA cq wcel cA cc0 wne wa cA c1 cA cdiv co cmul cq cA cq wcel cA
    cc0 wne simpl cA qreccl ovresd cA cq wcel cA cc0 wne wa c1 cA c1 cc wcel
    cA cq wcel cA cc0 wne wa ax-1cn a1i cA cq wcel cA cc0 wne wa cA cq wcel cA
    cc wcel cA cq wcel cA cc0 wne simpl cA qcn syl cA cq wcel cA cc0 wne simpr
    divcan2d eqtrd jca cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-rightinv
    c1 cA cdiv co cq wcel cA c1 cA cdiv co cmul cq cq cxp cres co c1 wceq wa
    cA cq c1 cA cdiv co c1 cmul cq cq cxp cres df-gd-rightinv biimpri syl jca
    cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-inv cA cq c1 cA cdiv co c1
    cmul cq cq cxp cres wgd-leftinv cA cq c1 cA cdiv co c1 cmul cq cq cxp cres
    wgd-rightinv wa cA cq c1 cA cdiv co c1 cmul cq cq cxp cres df-gd-inv
    biimpri syl
  $.
$}
${
  $( GOD1TEXT:12359:13132 $)
  $d u A $.
  gd-q-invertible-iff-nonzero.rational $e |- A e. QQ $.
  gd-q-invertible-iff-nonzero $p |- ( GodInvertible ( A , 1 , ( x. |` ( QQ X.
    QQ ) ) , QQ ) <-> A =/= 0 ) $=
    cA cq c1 cmul cq cq cxp cres wgd-invertible cA cc0 wne cA cq c1 cmul cq cq
    cxp cres wgd-invertible cA cq vu cv c1 cmul cq cq cxp cres wgd-inv vu cq
    wrex cA cc0 wne cA cq c1 cmul cq cq cxp cres wgd-invertible cA cq vu cv c1
    cmul cq cq cxp cres wgd-inv vu cq wrex vu cA cq c1 cmul cq cq cxp cres
    df-gd-invertible biimpi cA cq vu cv c1 cmul cq cq cxp cres wgd-inv cA cc0
    wne vu cq vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa vu
    cv cc0 wne cA cc0 wne wa cA cc0 wne vu cv cq wcel cA cq vu cv c1 cmul cq
    cq cxp cres wgd-inv wa vu cv cc0 wne cA cc0 wne wa vu cv cA cmul co cc0
    wne vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa vu cv cA
    cmul co c1 cc0 vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa
    vu cv cA cmul cq cq cxp cres co vu cv cA cmul co c1 vu cv cq wcel cA cq vu
    cv c1 cmul cq cq cxp cres wgd-inv wa vu cv cA cmul cq vu cv cq wcel cA cq
    vu cv c1 cmul cq cq cxp cres wgd-inv simpl cA cq wcel vu cv cq wcel cA cq
    vu cv c1 cmul cq cq cxp cres wgd-inv wa
    gd-q-invertible-iff-nonzero.rational a1i ovresd vu cv cq wcel cA cq vu cv
    c1 cmul cq cq cxp cres wgd-inv wa cA cq vu cv c1 cmul cq cq cxp cres
    wgd-leftinv vu cv cA cmul cq cq cxp cres co c1 wceq vu cv cq wcel cA cq vu
    cv c1 cmul cq cq cxp cres wgd-inv wa cA cq vu cv c1 cmul cq cq cxp cres
    wgd-inv cA cq vu cv c1 cmul cq cq cxp cres wgd-leftinv vu cv cq wcel cA cq
    vu cv c1 cmul cq cq cxp cres wgd-inv simpr cA cq vu cv c1 cmul cq cq cxp
    cres wgd-inv cA cq vu cv c1 cmul cq cq cxp cres wgd-leftinv cA cq vu cv c1
    cmul cq cq cxp cres wgd-rightinv cA cq vu cv c1 cmul cq cq cxp cres
    df-gd-inv simplbi syl cA cq vu cv c1 cmul cq cq cxp cres wgd-leftinv vu cv
    cq wcel vu cv cA cmul cq cq cxp cres co c1 wceq cA cq vu cv c1 cmul cq cq
    cxp cres df-gd-leftinv simprbi syl eqtr3d c1 cc0 wne vu cv cq wcel cA cq
    vu cv c1 cmul cq cq cxp cres wgd-inv wa ax-1ne0 a1i eqnetrd vu cv cq wcel
    cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa vu cv cc wcel cA cc wcel wa
    vu cv cc0 wne cA cc0 wne wa vu cv cA cmul co cc0 wne wb vu cv cq wcel cA
    cq vu cv c1 cmul cq cq cxp cres wgd-inv wa vu cv cc wcel cA cc wcel vu cv
    cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa vu cv cq wcel vu cv
    cc wcel vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv simpl vu
    cv qcn syl vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp cres wgd-inv wa cA
    cq wcel cA cc wcel cA cq wcel vu cv cq wcel cA cq vu cv c1 cmul cq cq cxp
    cres wgd-inv wa gd-q-invertible-iff-nonzero.rational a1i cA qcn syl jca vu
    cv cA mulne0b syl mpbird vu cv cc0 wne cA cc0 wne simpr syl rexlimiva syl
    cA cc0 wne cA cq vu cv c1 cmul cq cq cxp cres wgd-inv vu cq wrex cA cq c1
    cmul cq cq cxp cres wgd-invertible cA cc0 wne cA cq vu cv c1 cmul cq cq
    cxp cres wgd-inv cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-inv vu c1
    cA cdiv co cq vu cv c1 cA cdiv co wceq cA cq vu cv c1 cmul cq cq cxp cres
    wgd-leftinv cA cq vu cv c1 cmul cq cq cxp cres wgd-rightinv wa cA cq c1 cA
    cdiv co c1 cmul cq cq cxp cres wgd-leftinv cA cq c1 cA cdiv co c1 cmul cq
    cq cxp cres wgd-rightinv wa cA cq vu cv c1 cmul cq cq cxp cres wgd-inv cA
    cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-inv vu cv c1 cA cdiv co wceq
    cA cq vu cv c1 cmul cq cq cxp cres wgd-leftinv cA cq c1 cA cdiv co c1 cmul
    cq cq cxp cres wgd-leftinv cA cq vu cv c1 cmul cq cq cxp cres wgd-rightinv
    cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-rightinv vu cv c1 cA cdiv
    co wceq vu cv cq wcel vu cv cA cmul cq cq cxp cres co c1 wceq wa c1 cA
    cdiv co cq wcel c1 cA cdiv co cA cmul cq cq cxp cres co c1 wceq wa cA cq
    vu cv c1 cmul cq cq cxp cres wgd-leftinv cA cq c1 cA cdiv co c1 cmul cq cq
    cxp cres wgd-leftinv vu cv c1 cA cdiv co wceq vu cv cq wcel c1 cA cdiv co
    cq wcel vu cv cA cmul cq cq cxp cres co c1 wceq c1 cA cdiv co cA cmul cq
    cq cxp cres co c1 wceq vu cv c1 cA cdiv co cq eleq1 vu cv c1 cA cdiv co
    wceq vu cv cA cmul cq cq cxp cres co c1 cA cdiv co cA cmul cq cq cxp cres
    co c1 vu cv c1 cA cdiv co cA cmul cq cq cxp cres oveq1 eqeq1d anbi12d cA
    cq vu cv c1 cmul cq cq cxp cres wgd-leftinv vu cv cq wcel vu cv cA cmul cq
    cq cxp cres co c1 wceq wa wb vu cv c1 cA cdiv co wceq cA cq vu cv c1 cmul
    cq cq cxp cres df-gd-leftinv a1i cA cq c1 cA cdiv co c1 cmul cq cq cxp
    cres wgd-leftinv c1 cA cdiv co cq wcel c1 cA cdiv co cA cmul cq cq cxp
    cres co c1 wceq wa wb vu cv c1 cA cdiv co wceq cA cq c1 cA cdiv co c1 cmul
    cq cq cxp cres df-gd-leftinv a1i 3bitr4d vu cv c1 cA cdiv co wceq vu cv cq
    wcel cA vu cv cmul cq cq cxp cres co c1 wceq wa c1 cA cdiv co cq wcel cA
    c1 cA cdiv co cmul cq cq cxp cres co c1 wceq wa cA cq vu cv c1 cmul cq cq
    cxp cres wgd-rightinv cA cq c1 cA cdiv co c1 cmul cq cq cxp cres
    wgd-rightinv vu cv c1 cA cdiv co wceq vu cv cq wcel c1 cA cdiv co cq wcel
    cA vu cv cmul cq cq cxp cres co c1 wceq cA c1 cA cdiv co cmul cq cq cxp
    cres co c1 wceq vu cv c1 cA cdiv co cq eleq1 vu cv c1 cA cdiv co wceq cA
    vu cv cmul cq cq cxp cres co cA c1 cA cdiv co cmul cq cq cxp cres co c1 vu
    cv c1 cA cdiv co cA cmul cq cq cxp cres oveq2 eqeq1d anbi12d cA cq vu cv
    c1 cmul cq cq cxp cres wgd-rightinv vu cv cq wcel cA vu cv cmul cq cq cxp
    cres co c1 wceq wa wb vu cv c1 cA cdiv co wceq cA cq vu cv c1 cmul cq cq
    cxp cres df-gd-rightinv a1i cA cq c1 cA cdiv co c1 cmul cq cq cxp cres
    wgd-rightinv c1 cA cdiv co cq wcel cA c1 cA cdiv co cmul cq cq cxp cres co
    c1 wceq wa wb vu cv c1 cA cdiv co wceq cA cq c1 cA cdiv co c1 cmul cq cq
    cxp cres df-gd-rightinv a1i 3bitr4d anbi12d cA cq vu cv c1 cmul cq cq cxp
    cres wgd-inv cA cq vu cv c1 cmul cq cq cxp cres wgd-leftinv cA cq vu cv c1
    cmul cq cq cxp cres wgd-rightinv wa wb vu cv c1 cA cdiv co wceq cA cq vu
    cv c1 cmul cq cq cxp cres df-gd-inv a1i cA cq c1 cA cdiv co c1 cmul cq cq
    cxp cres wgd-inv cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-leftinv cA
    cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-rightinv wa wb vu cv c1 cA
    cdiv co wceq cA cq c1 cA cdiv co c1 cmul cq cq cxp cres df-gd-inv a1i
    3bitr4d cA cq wcel cA cc0 wne c1 cA cdiv co cq wcel
    gd-q-invertible-iff-nonzero.rational cA qreccl mpan cA cq wcel cA cc0 wne
    cA cq c1 cA cdiv co c1 cmul cq cq cxp cres wgd-inv
    gd-q-invertible-iff-nonzero.rational cA gd-q-reciprocal-reflection mpan
    rspcedvdw cA cq c1 cmul cq cq cxp cres wgd-invertible cA cq vu cv c1 cmul
    cq cq cxp cres wgd-inv vu cq wrex vu cA cq c1 cmul cq cq cxp cres
    df-gd-invertible biimpri syl impbii
  $.
$}
${
  $( GOD1TEXT:12359:13132 In additive notation the rational reflection is the negative. $)
  gd-q-additive-negative $p |- ( A e. QQ -> GodInv ( -u A , A , 0 , ( + |` (
    QQ X. QQ ) ) , QQ ) ) $=
    cA cq wcel cA cq cA cneg cc0 caddc cq cq cxp cres wgd-leftinv cA cq cA
    cneg cc0 caddc cq cq cxp cres wgd-rightinv wa cA cq cA cneg cc0 caddc cq
    cq cxp cres wgd-inv cA cq wcel cA cq cA cneg cc0 caddc cq cq cxp cres
    wgd-leftinv cA cq cA cneg cc0 caddc cq cq cxp cres wgd-rightinv cA cq wcel
    cA cneg cq wcel cA cneg cA caddc cq cq cxp cres co cc0 wceq wa cA cq cA
    cneg cc0 caddc cq cq cxp cres wgd-leftinv cA cq wcel cA cneg cq wcel cA
    cneg cA caddc cq cq cxp cres co cc0 wceq cA qnegcl cA cq wcel cA cneg cA
    caddc cq cq cxp cres co cA cneg cA caddc co cc0 cA cq wcel cA cneg cA
    caddc cq cA qnegcl cA cq wcel id ovresd cA cq wcel cA cneg cA caddc co cA
    cA cneg caddc co cc0 cA cq wcel cA cneg cc wcel cA cc wcel wa cA cneg cA
    caddc co cA cA cneg caddc co wceq cA cq wcel cA cneg cc wcel cA cc wcel cA
    cq wcel cA cneg cq wcel cA cneg cc wcel cA qnegcl cA cneg qcn syl cA qcn
    jca cA cneg cA addcom syl cA cq wcel cA cc wcel cA cA cneg caddc co cc0
    wceq cA qcn cA negid syl eqtrd eqtrd jca cA cq cA cneg cc0 caddc cq cq cxp
    cres wgd-leftinv cA cneg cq wcel cA cneg cA caddc cq cq cxp cres co cc0
    wceq wa cA cq cA cneg cc0 caddc cq cq cxp cres df-gd-leftinv biimpri syl
    cA cq wcel cA cneg cq wcel cA cA cneg caddc cq cq cxp cres co cc0 wceq wa
    cA cq cA cneg cc0 caddc cq cq cxp cres wgd-rightinv cA cq wcel cA cneg cq
    wcel cA cA cneg caddc cq cq cxp cres co cc0 wceq cA qnegcl cA cq wcel cA
    cA cneg caddc cq cq cxp cres co cA cA cneg caddc co cc0 cA cq wcel cA cA
    cneg caddc cq cA cq wcel id cA qnegcl ovresd cA cq wcel cA cc wcel cA cA
    cneg caddc co cc0 wceq cA qcn cA negid syl eqtrd jca cA cq cA cneg cc0
    caddc cq cq cxp cres wgd-rightinv cA cneg cq wcel cA cA cneg caddc cq cq
    cxp cres co cc0 wceq wa cA cq cA cneg cc0 caddc cq cq cxp cres
    df-gd-rightinv biimpri syl jca cA cq cA cneg cc0 caddc cq cq cxp cres
    wgd-inv cA cq cA cneg cc0 caddc cq cq cxp cres wgd-leftinv cA cq cA cneg
    cc0 caddc cq cq cxp cres wgd-rightinv wa cA cq cA cneg cc0 caddc cq cq cxp
    cres df-gd-inv biimpri syl
  $.
$}

${
  $( GOD1TEXT:13133:13917 The converse of a bijective self-map is its two-sided reflection. $)
  $d x y $.
  $d x y A $.
  $d x y E $.
  gd-endofunction-bijection-converse-reflection.set $e |- E e. _V $.
  gd-endofunction-bijection-converse-reflection.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-bijection-converse-reflection.bijection $e |- A : E -1-1-onto-> E $.
  gd-endofunction-bijection-converse-reflection $p |- GodInv ( `' A , A , ( _I
    |` E ) , G , ( E ^m E ) ) $=
    cA cE cE cmap co cA ccnv cid cE cres cG wgd-inv cA cE cE cmap co cA ccnv
    cid cE cres cG wgd-leftinv cA cE cE cmap co cA ccnv cid cE cres cG
    wgd-rightinv wa cA cE cE cmap co cA ccnv cid cE cres cG wgd-leftinv cA cE
    cE cmap co cA ccnv cid cE cres cG wgd-rightinv cA cE cE cmap co cA ccnv
    cid cE cres cG wgd-leftinv cA ccnv cE cE cmap co wcel cA ccnv cA cG co cid
    cE cres wceq wa cA ccnv cE cE cmap co wcel cA ccnv cA cG co cid cE cres
    wceq cA ccnv cE cE cmap co wcel cE cE cA ccnv wf cE cE cA ccnv wf1o cE cE
    cA ccnv wf cE cE cA wf1o cE cE cA ccnv wf1o
    gd-endofunction-bijection-converse-reflection.bijection cE cE cA f1ocnv
    ax-mp cE cE cA ccnv f1of ax-mp cE cE cA ccnv
    gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir cA ccnv cA
    cG co cA ccnv cA ccom cid cE cres cA ccnv cE cE cmap co wcel cA cE cE cmap
    co wcel wa cA ccnv cA cG co cA ccnv cA ccom wceq cA ccnv cE cE cmap co
    wcel cA cE cE cmap co wcel cA ccnv cE cE cmap co wcel cE cE cA ccnv wf cE
    cE cA ccnv wf1o cE cE cA ccnv wf cE cE cA wf1o cE cE cA ccnv wf1o
    gd-endofunction-bijection-converse-reflection.bijection cE cE cA f1ocnv
    ax-mp cE cE cA ccnv f1of ax-mp cE cE cA ccnv
    gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir cA cE cE
    cmap co wcel cE cE cA wf cE cE cA wf1o cE cE cA wf
    gd-endofunction-bijection-converse-reflection.bijection cE cE cA f1of
    ax-mp cE cE cA gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir pm3.2i vx vy
    cA ccnv cA cE cG gd-endofunction-bijection-converse-reflection.graph
    gd-endofunction-compose-value ax-mp cE cE cA wf1o cA ccnv cA ccom cid cE
    cres wceq gd-endofunction-bijection-converse-reflection.bijection cE cE cA
    f1ococnv1 ax-mp eqtri pm3.2i cA cE cE cmap co cA ccnv cid cE cres cG
    df-gd-leftinv mpbir cA cE cE cmap co cA ccnv cid cE cres cG wgd-rightinv
    cA ccnv cE cE cmap co wcel cA cA ccnv cG co cid cE cres wceq wa cA ccnv cE
    cE cmap co wcel cA cA ccnv cG co cid cE cres wceq cA ccnv cE cE cmap co
    wcel cE cE cA ccnv wf cE cE cA ccnv wf1o cE cE cA ccnv wf cE cE cA wf1o cE
    cE cA ccnv wf1o gd-endofunction-bijection-converse-reflection.bijection cE
    cE cA f1ocnv ax-mp cE cE cA ccnv f1of ax-mp cE cE cA ccnv
    gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir cA cA ccnv
    cG co cA cA ccnv ccom cid cE cres cA cE cE cmap co wcel cA ccnv cE cE cmap
    co wcel wa cA cA ccnv cG co cA cA ccnv ccom wceq cA cE cE cmap co wcel cA
    ccnv cE cE cmap co wcel cA cE cE cmap co wcel cE cE cA wf cE cE cA wf1o cE
    cE cA wf gd-endofunction-bijection-converse-reflection.bijection cE cE cA
    f1of ax-mp cE cE cA gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir cA ccnv cE
    cE cmap co wcel cE cE cA ccnv wf cE cE cA ccnv wf1o cE cE cA ccnv wf cE cE
    cA wf1o cE cE cA ccnv wf1o
    gd-endofunction-bijection-converse-reflection.bijection cE cE cA f1ocnv
    ax-mp cE cE cA ccnv f1of ax-mp cE cE cA ccnv
    gd-endofunction-bijection-converse-reflection.set
    gd-endofunction-bijection-converse-reflection.set elmap mpbir pm3.2i vx vy
    cA cA ccnv cE cG gd-endofunction-bijection-converse-reflection.graph
    gd-endofunction-compose-value ax-mp cE cE cA wf1o cA cA ccnv ccom cid cE
    cres wceq gd-endofunction-bijection-converse-reflection.bijection cE cE cA
    f1ococnv2 ax-mp eqtri pm3.2i cA cE cE cmap co cA ccnv cid cE cres cG
    df-gd-rightinv mpbir pm3.2i cA cE cE cmap co cA ccnv cid cE cres cG
    df-gd-inv mpbir
  $.
$}

${
  $( GOD1TEXT:13133:13917 $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  gd-endofunction-left-implies-injective.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-left-implies-injective.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-left-implies-injective $p |- ( E. u e. ( E ^m E ) GodLeftInv
    ( u , A , ( _I |` E ) , G , ( E ^m E ) ) -> A : E -1-1-> E ) $=
    cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cE cE cA wf1 vu cE cE
    cmap co cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cE cE cA wf vu
    cv cA ccom cid cE cres wceq wa cE cE cA wf1 cA cE cE cmap co vu cv cid cE
    cres cG wgd-leftinv cE cE cA wf vu cv cA ccom cid cE cres wceq cE cE cA wf
    cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cA cE cE cmap co wcel cE
    cE cA wf gd-endofunction-left-implies-injective.endomap cA cE cE elmapi
    ax-mp a1i cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu cv cA cG co
    vu cv cA ccom cid cE cres cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cv cE cE cmap co wcel cA cE cE cmap co wcel wa vu cv cA cG
    co vu cv cA ccom wceq cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu
    cv cE cE cmap co wcel cA cE cE cmap co wcel cA cE cE cmap co vu cv cid cE
    cres cG wgd-leftinv vu cv cE cE cmap co wcel vu cv cA cG co cid cE cres
    wceq wa vu cv cE cE cmap co wcel cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cv cE cE cmap co wcel vu cv cA cG co cid cE cres wceq wa cA
    cE cE cmap co vu cv cid cE cres cG df-gd-leftinv biimpi vu cv cE cE cmap
    co wcel vu cv cA cG co cid cE cres wceq simpl syl cA cE cE cmap co wcel cA
    cE cE cmap co vu cv cid cE cres cG wgd-leftinv
    gd-endofunction-left-implies-injective.endomap a1i jca vx vy vu cv cA cE
    cG gd-endofunction-left-implies-injective.graph
    gd-endofunction-compose-value syl cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cv cE cE cmap co wcel vu cv cA cG co cid cE cres wceq wa vu
    cv cA cG co cid cE cres wceq cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cv cE cE cmap co wcel vu cv cA cG co cid cE cres wceq wa cA
    cE cE cmap co vu cv cid cE cres cG df-gd-leftinv biimpi vu cv cE cE cmap
    co wcel vu cv cA cG co cid cE cres wceq simpr syl eqtr3d jca cE cE vu cv
    cA fcof1 syl rexlimivw
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  gd-endofunction-right-implies-surjective.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-right-implies-surjective.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-right-implies-surjective $p |- ( E. u e. ( E ^m E )
    GodRightInv ( u , A , ( _I |` E ) , G , ( E ^m E ) ) -> A : E -onto-> E )
    $=
    cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv cE cE cA wfo vu cE cE
    cmap co cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv cE cE cA wf cE
    cE vu cv wf cA vu cv ccom cid cE cres wceq w3a cE cE cA wfo cA cE cE cmap
    co vu cv cid cE cres cG wgd-rightinv cE cE cA wf cE cE vu cv wf cA vu cv
    ccom cid cE cres wceq cE cE cA wf cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv cA cE cE cmap co wcel cE cE cA wf
    gd-endofunction-right-implies-surjective.endomap cA cE cE elmapi ax-mp a1i
    cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv vu cv cE cE cmap co
    wcel cE cE vu cv wf cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv vu
    cv cE cE cmap co wcel cA vu cv cG co cid cE cres wceq wa vu cv cE cE cmap
    co wcel cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv vu cv cE cE
    cmap co wcel cA vu cv cG co cid cE cres wceq wa cA cE cE cmap co vu cv cid
    cE cres cG df-gd-rightinv biimpi vu cv cE cE cmap co wcel cA vu cv cG co
    cid cE cres wceq simpl syl vu cv cE cE elmapi syl cA cE cE cmap co vu cv
    cid cE cres cG wgd-rightinv cA vu cv cG co cA vu cv ccom cid cE cres cA cE
    cE cmap co vu cv cid cE cres cG wgd-rightinv cA cE cE cmap co wcel vu cv
    cE cE cmap co wcel wa cA vu cv cG co cA vu cv ccom wceq cA cE cE cmap co
    vu cv cid cE cres cG wgd-rightinv cA cE cE cmap co wcel vu cv cE cE cmap
    co wcel cA cE cE cmap co wcel cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv gd-endofunction-right-implies-surjective.endomap a1i cA cE cE
    cmap co vu cv cid cE cres cG wgd-rightinv vu cv cE cE cmap co wcel cA vu
    cv cG co cid cE cres wceq wa vu cv cE cE cmap co wcel cA cE cE cmap co vu
    cv cid cE cres cG wgd-rightinv vu cv cE cE cmap co wcel cA vu cv cG co cid
    cE cres wceq wa cA cE cE cmap co vu cv cid cE cres cG df-gd-rightinv
    biimpi vu cv cE cE cmap co wcel cA vu cv cG co cid cE cres wceq simpl syl
    jca vx vy cA vu cv cE cG gd-endofunction-right-implies-surjective.graph
    gd-endofunction-compose-value syl cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv vu cv cE cE cmap co wcel cA vu cv cG co cid cE cres wceq wa
    cA vu cv cG co cid cE cres wceq cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv vu cv cE cE cmap co wcel cA vu cv cG co cid cE cres wceq wa
    cA cE cE cmap co vu cv cid cE cres cG df-gd-rightinv biimpi vu cv cE cE
    cmap co wcel cA vu cv cG co cid cE cres wceq simpr syl eqtr3d 3jca cE cE
    vu cv cA fcofo syl rexlimivw
  $.
$}
${
  $( GOD1TEXT:13133:13917 Extend the inverse on the image by a constant on its complement. $)
  $d x y $.
  $d x y E $.
  $d x y A $.
  $d x y T $.
  gd-endofunction-injective-extension.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-injective-extension.set $e |- E e. _V $.
  gd-endofunction-injective-extension.injective $e |- A : E -1-1-> E $.
  gd-endofunction-injective-extension $p |- ( T e. E -> GodLeftInv ( ( `' A u.
    ( ( E \ ran A ) X. { T } ) ) , A , ( _I |` E ) , G , ( E ^m E ) ) ) $=
    cT cE wcel cA ccnv cE cA crn cdif cT csn cxp cun cE cE cmap co wcel cA
    ccnv cE cA crn cdif cT csn cxp cun cA cG co cid cE cres wceq wa cA cE cE
    cmap co cA ccnv cE cA crn cdif cT csn cxp cun cid cE cres cG wgd-leftinv
    cT cE wcel cA ccnv cE cA crn cdif cT csn cxp cun cE cE cmap co wcel cA
    ccnv cE cA crn cdif cT csn cxp cun cA cG co cid cE cres wceq cT cE wcel cE
    cE cA ccnv cE cA crn cdif cT csn cxp cun wf cA ccnv cE cA crn cdif cT csn
    cxp cun cE cE cmap co wcel cT cE wcel cA crn cE cA crn cdif cun cE cA ccnv
    cE cA crn cdif cT csn cxp cun wf cE cE cA ccnv cE cA crn cdif cT csn cxp
    cun wf cT cE wcel cA crn cE cA ccnv wf cE cA crn cdif cE cE cA crn cdif cT
    csn cxp wf cA ccnv cA crn cE cA crn cdif cin cres cE cA crn cdif cT csn
    cxp cA crn cE cA crn cdif cin cres wceq w3a cA crn cE cA crn cdif cun cE
    cA ccnv cE cA crn cdif cT csn cxp cun wf cT cE wcel cA crn cE cA ccnv wf
    cE cA crn cdif cE cE cA crn cdif cT csn cxp wf cA ccnv cA crn cE cA crn
    cdif cin cres cE cA crn cdif cT csn cxp cA crn cE cA crn cdif cin cres
    wceq cA crn cE cA ccnv wf cT cE wcel cA crn cE cA ccnv wf1o cA crn cE cA
    ccnv wf cE cA crn cA wf1o cA crn cE cA ccnv wf1o cE cE cA wf1 cE cA crn cA
    wf1o gd-endofunction-injective-extension.injective cE cE cA f1f1orn ax-mp
    cE cA crn cA f1ocnv ax-mp cA crn cE cA ccnv f1of ax-mp a1i cT cE wcel cE
    cA crn cdif cT csn cE cA crn cdif cT csn cxp wf cT csn cE wss wa cE cA crn
    cdif cE cE cA crn cdif cT csn cxp wf cT cE wcel cE cA crn cdif cT csn cE
    cA crn cdif cT csn cxp wf cT csn cE wss cE cA crn cdif cT cE fconstg cT cE
    snssi jca cE cA crn cdif cT csn cE cE cA crn cdif cT csn cxp fss syl cA
    ccnv cA crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp cA crn cE cA
    crn cdif cin cres wceq cT cE wcel cA ccnv cA crn cE cA crn cdif cin cres
    c0 cE cA crn cdif cT csn cxp cA crn cE cA crn cdif cin cres cA ccnv cA crn
    cE cA crn cdif cin cres cA ccnv c0 cres c0 cA crn cE cA crn cdif cin c0 cA
    ccnv cA crn cE disjdif reseq2i cA ccnv res0 eqtri cE cA crn cdif cT csn
    cxp cA crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp c0 cres c0 cA
    crn cE cA crn cdif cin c0 cE cA crn cdif cT csn cxp cA crn cE disjdif
    reseq2i cE cA crn cdif cT csn cxp res0 eqtri eqtr4i a1i 3jca cA crn cE cA
    crn cdif cE cA ccnv cE cA crn cdif cT csn cxp fresaun syl cA crn cE cA crn
    cdif cun cE cE cA ccnv cE cA crn cdif cT csn cxp cun cA crn cE wss cA crn
    cE cA crn cdif cun cE wceq cE cE cA wf cA crn cE wss cE cE cA wf1 cE cE cA
    wf gd-endofunction-injective-extension.injective cE cE cA f1f ax-mp cE cE
    cA frn ax-mp cA crn cE undif mpbi feq2i sylib cA ccnv cE cA crn cdif cT
    csn cxp cun cE cE cmap co wcel cE cE cA ccnv cE cA crn cdif cT csn cxp cun
    wf cE cE cA ccnv cE cA crn cdif cT csn cxp cun
    gd-endofunction-injective-extension.set
    gd-endofunction-injective-extension.set elmap biimpri syl cT cE wcel cA
    ccnv cE cA crn cdif cT csn cxp cun cA cG co cA ccnv cE cA crn cdif cT csn
    cxp cun cA ccom cid cE cres cT cE wcel cA ccnv cE cA crn cdif cT csn cxp
    cun cE cE cmap co wcel cA cE cE cmap co wcel wa cA ccnv cE cA crn cdif cT
    csn cxp cun cA cG co cA ccnv cE cA crn cdif cT csn cxp cun cA ccom wceq cT
    cE wcel cA ccnv cE cA crn cdif cT csn cxp cun cE cE cmap co wcel cA cE cE
    cmap co wcel cT cE wcel cE cE cA ccnv cE cA crn cdif cT csn cxp cun wf cA
    ccnv cE cA crn cdif cT csn cxp cun cE cE cmap co wcel cT cE wcel cA crn cE
    cA crn cdif cun cE cA ccnv cE cA crn cdif cT csn cxp cun wf cE cE cA ccnv
    cE cA crn cdif cT csn cxp cun wf cT cE wcel cA crn cE cA ccnv wf cE cA crn
    cdif cE cE cA crn cdif cT csn cxp wf cA ccnv cA crn cE cA crn cdif cin
    cres cE cA crn cdif cT csn cxp cA crn cE cA crn cdif cin cres wceq w3a cA
    crn cE cA crn cdif cun cE cA ccnv cE cA crn cdif cT csn cxp cun wf cT cE
    wcel cA crn cE cA ccnv wf cE cA crn cdif cE cE cA crn cdif cT csn cxp wf
    cA ccnv cA crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp cA crn cE
    cA crn cdif cin cres wceq cA crn cE cA ccnv wf cT cE wcel cA crn cE cA
    ccnv wf1o cA crn cE cA ccnv wf cE cA crn cA wf1o cA crn cE cA ccnv wf1o cE
    cE cA wf1 cE cA crn cA wf1o gd-endofunction-injective-extension.injective
    cE cE cA f1f1orn ax-mp cE cA crn cA f1ocnv ax-mp cA crn cE cA ccnv f1of
    ax-mp a1i cT cE wcel cE cA crn cdif cT csn cE cA crn cdif cT csn cxp wf cT
    csn cE wss wa cE cA crn cdif cE cE cA crn cdif cT csn cxp wf cT cE wcel cE
    cA crn cdif cT csn cE cA crn cdif cT csn cxp wf cT csn cE wss cE cA crn
    cdif cT cE fconstg cT cE snssi jca cE cA crn cdif cT csn cE cE cA crn cdif
    cT csn cxp fss syl cA ccnv cA crn cE cA crn cdif cin cres cE cA crn cdif
    cT csn cxp cA crn cE cA crn cdif cin cres wceq cT cE wcel cA ccnv cA crn
    cE cA crn cdif cin cres c0 cE cA crn cdif cT csn cxp cA crn cE cA crn cdif
    cin cres cA ccnv cA crn cE cA crn cdif cin cres cA ccnv c0 cres c0 cA crn
    cE cA crn cdif cin c0 cA ccnv cA crn cE disjdif reseq2i cA ccnv res0 eqtri
    cE cA crn cdif cT csn cxp cA crn cE cA crn cdif cin cres cE cA crn cdif cT
    csn cxp c0 cres c0 cA crn cE cA crn cdif cin c0 cE cA crn cdif cT csn cxp
    cA crn cE disjdif reseq2i cE cA crn cdif cT csn cxp res0 eqtri eqtr4i a1i
    3jca cA crn cE cA crn cdif cE cA ccnv cE cA crn cdif cT csn cxp fresaun
    syl cA crn cE cA crn cdif cun cE cE cA ccnv cE cA crn cdif cT csn cxp cun
    cA crn cE wss cA crn cE cA crn cdif cun cE wceq cE cE cA wf cA crn cE wss
    cE cE cA wf1 cE cE cA wf gd-endofunction-injective-extension.injective cE
    cE cA f1f ax-mp cE cE cA frn ax-mp cA crn cE undif mpbi feq2i sylib cA
    ccnv cE cA crn cdif cT csn cxp cun cE cE cmap co wcel cE cE cA ccnv cE cA
    crn cdif cT csn cxp cun wf cE cE cA ccnv cE cA crn cdif cT csn cxp cun
    gd-endofunction-injective-extension.set
    gd-endofunction-injective-extension.set elmap biimpri syl cA cE cE cmap co
    wcel cT cE wcel cA cE cE cmap co wcel cE cE cA wf cE cE cA wf1 cE cE cA wf
    gd-endofunction-injective-extension.injective cE cE cA f1f ax-mp cE cE cA
    gd-endofunction-injective-extension.set
    gd-endofunction-injective-extension.set elmap mpbir a1i jca vx vy cA ccnv
    cE cA crn cdif cT csn cxp cun cA cE cG
    gd-endofunction-injective-extension.graph gd-endofunction-compose-value
    syl cT cE wcel cA ccnv cE cA crn cdif cT csn cxp cun cA ccom cA ccnv cA
    ccom cid cE cres cT cE wcel cA ccnv cE cA crn cdif cT csn cxp cun cA ccom
    cA ccnv cE cA crn cdif cT csn cxp cun cA crn cres cA ccom cA ccnv cA ccom
    cA ccnv cE cA crn cdif cT csn cxp cun cA ccom cA ccnv cE cA crn cdif cT
    csn cxp cun cA crn cres cA ccom wceq cT cE wcel cA ccnv cE cA crn cdif cT
    csn cxp cun cA crn cres cA ccom cA ccnv cE cA crn cdif cT csn cxp cun cA
    ccom cA crn cA crn wss cA ccnv cE cA crn cdif cT csn cxp cun cA crn cres
    cA ccom cA ccnv cE cA crn cdif cT csn cxp cun cA ccom wceq cA crn ssid cA
    ccnv cE cA crn cdif cT csn cxp cun cA cA crn cores ax-mp eqcomi a1i cT cE
    wcel cA ccnv cE cA crn cdif cT csn cxp cun cA crn cres cA ccnv cA cT cE
    wcel cA crn cE cA ccnv wf cE cA crn cdif cE cE cA crn cdif cT csn cxp wf
    cA ccnv cA crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp cA crn cE
    cA crn cdif cin cres wceq w3a cA ccnv cE cA crn cdif cT csn cxp cun cA crn
    cres cA ccnv wceq cT cE wcel cA crn cE cA ccnv wf cE cA crn cdif cE cE cA
    crn cdif cT csn cxp wf cA ccnv cA crn cE cA crn cdif cin cres cE cA crn
    cdif cT csn cxp cA crn cE cA crn cdif cin cres wceq cA crn cE cA ccnv wf
    cT cE wcel cA crn cE cA ccnv wf1o cA crn cE cA ccnv wf cE cA crn cA wf1o
    cA crn cE cA ccnv wf1o cE cE cA wf1 cE cA crn cA wf1o
    gd-endofunction-injective-extension.injective cE cE cA f1f1orn ax-mp cE cA
    crn cA f1ocnv ax-mp cA crn cE cA ccnv f1of ax-mp a1i cT cE wcel cE cA crn
    cdif cT csn cE cA crn cdif cT csn cxp wf cT csn cE wss wa cE cA crn cdif
    cE cE cA crn cdif cT csn cxp wf cT cE wcel cE cA crn cdif cT csn cE cA crn
    cdif cT csn cxp wf cT csn cE wss cE cA crn cdif cT cE fconstg cT cE snssi
    jca cE cA crn cdif cT csn cE cE cA crn cdif cT csn cxp fss syl cA ccnv cA
    crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp cA crn cE cA crn
    cdif cin cres wceq cT cE wcel cA ccnv cA crn cE cA crn cdif cin cres c0 cE
    cA crn cdif cT csn cxp cA crn cE cA crn cdif cin cres cA ccnv cA crn cE cA
    crn cdif cin cres cA ccnv c0 cres c0 cA crn cE cA crn cdif cin c0 cA ccnv
    cA crn cE disjdif reseq2i cA ccnv res0 eqtri cE cA crn cdif cT csn cxp cA
    crn cE cA crn cdif cin cres cE cA crn cdif cT csn cxp c0 cres c0 cA crn cE
    cA crn cdif cin c0 cE cA crn cdif cT csn cxp cA crn cE disjdif reseq2i cE
    cA crn cdif cT csn cxp res0 eqtri eqtr4i a1i 3jca cA crn cE cA crn cdif cE
    cA ccnv cE cA crn cdif cT csn cxp fresaunres1 syl coeq1d eqtrd cA ccnv cA
    ccom cid cE cres wceq cT cE wcel cE cE cA wf1 cA ccnv cA ccom cid cE cres
    wceq gd-endofunction-injective-extension.injective cE cE cA f1cocnv1 ax-mp
    a1i eqtrd eqtrd jca cA cE cE cmap co cA ccnv cE cA crn cdif cT csn cxp cun
    cid cE cres cG df-gd-leftinv sylibr
  $.
$}
${
  $( GOD1TEXT:13133:13917 The argument also covers the empty set. $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  $d x y u t $.
  $d u t A $.
  $d u t E $.
  $d u t G $.
  gd-endofunction-injective-has-left.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-injective-has-left.set $e |- E e. _V $.
  gd-endofunction-injective-has-left.injective $e |- A : E -1-1-> E $.
  gd-endofunction-injective-has-left $p |- E. u e. ( E ^m E ) GodLeftInv ( u ,
    A , ( _I |` E ) , G , ( E ^m E ) ) $=
    cE c0 wceq cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu cE cE cmap
    co wrex cE c0 wceq cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cA cE
    cE cmap co cid cE cres cid cE cres cG wgd-leftinv vu cid cE cres cE cE
    cmap co vu cv cid cE cres wceq vu cv cE cE cmap co wcel vu cv cA cG co cid
    cE cres wceq wa cid cE cres cE cE cmap co wcel cid cE cres cA cG co cid cE
    cres wceq wa cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cA cE cE
    cmap co cid cE cres cid cE cres cG wgd-leftinv vu cv cid cE cres wceq vu
    cv cE cE cmap co wcel cid cE cres cE cE cmap co wcel vu cv cA cG co cid cE
    cres wceq cid cE cres cA cG co cid cE cres wceq vu cv cid cE cres cE cE
    cmap co eleq1 vu cv cid cE cres wceq vu cv cA cG co cid cE cres cA cG co
    cid cE cres vu cv cid cE cres cA cG oveq1 eqeq1d anbi12d cA cE cE cmap co
    vu cv cid cE cres cG wgd-leftinv vu cv cE cE cmap co wcel vu cv cA cG co
    cid cE cres wceq wa wb vu cv cid cE cres wceq cA cE cE cmap co vu cv cid
    cE cres cG df-gd-leftinv a1i cA cE cE cmap co cid cE cres cid cE cres cG
    wgd-leftinv cid cE cres cE cE cmap co wcel cid cE cres cA cG co cid cE
    cres wceq wa wb vu cv cid cE cres wceq cA cE cE cmap co cid cE cres cid cE
    cres cG df-gd-leftinv a1i 3bitr4d cid cE cres cE cE cmap co wcel cE c0
    wceq cid cE cres cE cE cmap co wcel cE cE cid cE cres wf cE cE cid cE cres
    wf1o cE cE cid cE cres wf cE f1oi cE cE cid cE cres f1of ax-mp cE cE cid
    cE cres gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.set elmap mpbir a1i cE c0 wceq cid cE
    cres cE cE cmap co wcel cid cE cres cA cG co cid cE cres wceq wa cA cE cE
    cmap co cid cE cres cid cE cres cG wgd-leftinv cE c0 wceq cid cE cres cE
    cE cmap co wcel cid cE cres cA cG co cid cE cres wceq cid cE cres cE cE
    cmap co wcel cE c0 wceq cid cE cres cE cE cmap co wcel cE cE cid cE cres
    wf cE cE cid cE cres wf1o cE cE cid cE cres wf cE f1oi cE cE cid cE cres
    f1of ax-mp cE cE cid cE cres gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.set elmap mpbir a1i cE c0 wceq cid cE
    cres cA cG co cid cE cres cA ccom cid cE cres cE c0 wceq cid cE cres cE cE
    cmap co wcel cA cE cE cmap co wcel wa cid cE cres cA cG co cid cE cres cA
    ccom wceq cE c0 wceq cid cE cres cE cE cmap co wcel cA cE cE cmap co wcel
    cid cE cres cE cE cmap co wcel cE c0 wceq cid cE cres cE cE cmap co wcel
    cE cE cid cE cres wf cE cE cid cE cres wf1o cE cE cid cE cres wf cE f1oi
    cE cE cid cE cres f1of ax-mp cE cE cid cE cres
    gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.set elmap mpbir a1i cA cE cE cmap co
    wcel cE c0 wceq cA cE cE cmap co wcel cE cE cA wf cE cE cA wf1 cE cE cA wf
    gd-endofunction-injective-has-left.injective cE cE cA f1f ax-mp cE cE cA
    gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.set elmap mpbir a1i jca vx vy cid cE
    cres cA cE cG gd-endofunction-injective-has-left.graph
    gd-endofunction-compose-value syl cE c0 wceq cid cE cres cA ccom cA cid cE
    cres cid cE cres cA ccom cA wceq cE c0 wceq cE cE cA wf cid cE cres cA
    ccom cA wceq cE cE cA wf1 cE cE cA wf
    gd-endofunction-injective-has-left.injective cE cE cA f1f ax-mp cE cE cA
    fcoi2 ax-mp a1i cE c0 wceq cA c0 cid cE cres cE c0 wceq cA c0 wceq cE cE
    cA wf cE c0 wceq cA c0 wceq wb cE cE cA wf1 cE cE cA wf
    gd-endofunction-injective-has-left.injective cE cE cA f1f ax-mp cA cE cE
    f0dom0 ax-mp biimpi cE c0 wceq cid cE cres c0 wceq cE cE cid cE cres wf cE
    c0 wceq cid cE cres c0 wceq wb cE cE cid cE cres wf1o cE cE cid cE cres wf
    cE f1oi cE cE cid cE cres f1of ax-mp cid cE cres cE cE f0dom0 ax-mp biimpi
    eqtr4d eqtrd eqtrd jca cA cE cE cmap co cid cE cres cid cE cres cG
    df-gd-leftinv sylibr rspcedvdw cE c0 wceq wn cE c0 wne cA cE cE cmap co vu
    cv cid cE cres cG wgd-leftinv vu cE cE cmap co wrex cE c0 neqne cE c0 wne
    vt cv cE wcel vt wex cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu
    cE cE cmap co wrex cE c0 wne vt cv cE wcel vt wex vt cE n0 biimpi vt cv cE
    wcel cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu cE cE cmap co
    wrex vt vt cv cE wcel cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cA
    cE cE cmap co cA ccnv cE cA crn cdif vt cv csn cxp cun cid cE cres cG
    wgd-leftinv vu cA ccnv cE cA crn cdif vt cv csn cxp cun cE cE cmap co vu
    cv cA ccnv cE cA crn cdif vt cv csn cxp cun wceq vu cv cE cE cmap co wcel
    vu cv cA cG co cid cE cres wceq wa cA ccnv cE cA crn cdif vt cv csn cxp
    cun cE cE cmap co wcel cA ccnv cE cA crn cdif vt cv csn cxp cun cA cG co
    cid cE cres wceq wa cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv cA
    cE cE cmap co cA ccnv cE cA crn cdif vt cv csn cxp cun cid cE cres cG
    wgd-leftinv vu cv cA ccnv cE cA crn cdif vt cv csn cxp cun wceq vu cv cE
    cE cmap co wcel cA ccnv cE cA crn cdif vt cv csn cxp cun cE cE cmap co
    wcel vu cv cA cG co cid cE cres wceq cA ccnv cE cA crn cdif vt cv csn cxp
    cun cA cG co cid cE cres wceq vu cv cA ccnv cE cA crn cdif vt cv csn cxp
    cun cE cE cmap co eleq1 vu cv cA ccnv cE cA crn cdif vt cv csn cxp cun
    wceq vu cv cA cG co cA ccnv cE cA crn cdif vt cv csn cxp cun cA cG co cid
    cE cres vu cv cA ccnv cE cA crn cdif vt cv csn cxp cun cA cG oveq1 eqeq1d
    anbi12d cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu cv cE cE cmap
    co wcel vu cv cA cG co cid cE cres wceq wa wb vu cv cA ccnv cE cA crn cdif
    vt cv csn cxp cun wceq cA cE cE cmap co vu cv cid cE cres cG df-gd-leftinv
    a1i cA cE cE cmap co cA ccnv cE cA crn cdif vt cv csn cxp cun cid cE cres
    cG wgd-leftinv cA ccnv cE cA crn cdif vt cv csn cxp cun cE cE cmap co wcel
    cA ccnv cE cA crn cdif vt cv csn cxp cun cA cG co cid cE cres wceq wa wb
    vu cv cA ccnv cE cA crn cdif vt cv csn cxp cun wceq cA cE cE cmap co cA
    ccnv cE cA crn cdif vt cv csn cxp cun cid cE cres cG df-gd-leftinv a1i
    3bitr4d vt cv cE wcel cA cE cE cmap co cA ccnv cE cA crn cdif vt cv csn
    cxp cun cid cE cres cG wgd-leftinv cA ccnv cE cA crn cdif vt cv csn cxp
    cun cE cE cmap co wcel vx vy cA vt cv cE cG
    gd-endofunction-injective-has-left.graph
    gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.injective
    gd-endofunction-injective-extension cA cE cE cmap co cA ccnv cE cA crn
    cdif vt cv csn cxp cun cid cE cres cG wgd-leftinv cA ccnv cE cA crn cdif
    vt cv csn cxp cun cE cE cmap co wcel cA ccnv cE cA crn cdif vt cv csn cxp
    cun cA cG co cid cE cres wceq cA cE cE cmap co cA ccnv cE cA crn cdif vt
    cv csn cxp cun cid cE cres cG df-gd-leftinv simplbi syl vx vy cA vt cv cE
    cG gd-endofunction-injective-has-left.graph
    gd-endofunction-injective-has-left.set
    gd-endofunction-injective-has-left.injective
    gd-endofunction-injective-extension rspcedvdw exlimiv syl syl pm2.61i
  $.
$}
${
  $( GOD1TEXT:13133:13917 A choice subfunction of the converse is a section. $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  gd-endofunction-choice-section.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-choice-section.set $e |- E e. _V $.
  gd-endofunction-choice-section.surjective $e |- A : E -onto-> E $.
  gd-endofunction-choice-section $p |- ( ( u C_ `' A /\ u Fn dom `' A ) ->
    GodRightInv ( u , A , ( _I |` E ) , G , ( E ^m E ) ) ) $=
    vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE cE cmap co wcel cA vu
    cv cG co cid cE cres wceq wa cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE cE cmap
    co wcel cA vu cv cG co cid cE cres wceq vu cv cA ccnv wss vu cv cA ccnv
    cdm wfn wa cE cE vu cv wf vu cv cE cE cmap co wcel vu cv cA ccnv wss vu cv
    cA ccnv cdm wfn wa vu cv cE wfn vu cv crn cE wss wa cE cE vu cv wf vu cv
    cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu cv crn cE wss vu cv
    cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cA ccnv cdm wfn vu cv cE wfn vu
    cv cA ccnv wss vu cv cA ccnv cdm wfn simpr cA ccnv cdm cE vu cv cA ccnv
    cdm cA crn cE cA crn cA ccnv cdm cA df-rn eqcomi cE cE cA wfo cA crn cE
    wceq gd-endofunction-choice-section.surjective cE cE cA forn ax-mp
    eqtri fneq2i sylib vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv crn cA
    ccnv crn wss vu cv crn cE wss vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa
    vu cv cA ccnv wss vu cv crn cA ccnv crn wss vu cv cA ccnv wss vu cv cA
    ccnv cdm wfn simpl vu cv cA ccnv rnss syl cA ccnv crn cE vu cv crn cA ccnv
    crn cA cdm cE cA rncnv cE cE cA cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp fdmi
    eqtri sseq2i sylib jca cE cE vu cv df-f sylibr vu cv cE cE cmap co wcel cE
    cE vu cv wf cE cE vu cv gd-endofunction-choice-section.set
    gd-endofunction-choice-section.set elmap biimpri syl vu cv cA ccnv
    wss vu cv cA ccnv cdm wfn wa cA vu cv cG co cA vu cv ccom cid cE cres vu
    cv cA ccnv wss vu cv cA ccnv cdm wfn wa cA cE cE cmap co wcel vu cv cE cE
    cmap co wcel wa cA vu cv cG co cA vu cv ccom wceq vu cv cA ccnv wss vu cv
    cA ccnv cdm wfn wa cA cE cE cmap co wcel vu cv cE cE cmap co wcel cA cE cE
    cmap co wcel vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cA cE cE cmap co
    wcel cE cE cA wf cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp cE cE
    cA gd-endofunction-choice-section.set
    gd-endofunction-choice-section.set elmap mpbir a1i vu cv cA ccnv wss
    vu cv cA ccnv cdm wfn wa cE cE vu cv wf vu cv cE cE cmap co wcel vu cv cA
    ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu cv crn cE wss wa cE cE
    vu cv wf vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu cv crn
    cE wss vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cA ccnv cdm wfn vu
    cv cE wfn vu cv cA ccnv wss vu cv cA ccnv cdm wfn simpr cA ccnv cdm cE vu
    cv cA ccnv cdm cA crn cE cA crn cA ccnv cdm cA df-rn eqcomi cE cE cA wfo
    cA crn cE wceq gd-endofunction-choice-section.surjective cE cE cA
    forn ax-mp eqtri fneq2i sylib vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa
    vu cv crn cA ccnv crn wss vu cv crn cE wss vu cv cA ccnv wss vu cv cA ccnv
    cdm wfn wa vu cv cA ccnv wss vu cv crn cA ccnv crn wss vu cv cA ccnv wss
    vu cv cA ccnv cdm wfn simpl vu cv cA ccnv rnss syl cA ccnv crn cE vu cv
    crn cA ccnv crn cA cdm cE cA rncnv cE cE cA cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp fdmi
    eqtri sseq2i sylib jca cE cE vu cv df-f sylibr vu cv cE cE cmap co wcel cE
    cE vu cv wf cE cE vu cv gd-endofunction-choice-section.set
    gd-endofunction-choice-section.set elmap biimpri syl jca vx vy cA vu
    cv cE cG gd-endofunction-choice-section.graph
    gd-endofunction-compose-value syl vu cv cA ccnv wss vu cv cA ccnv cdm wfn
    wa cA vu cv ccom cid cE cres wceq cA vu cv ccom cid cE cres wss vu cv cA
    ccnv wss vu cv cA ccnv cdm wfn wa cA vu cv ccom cA cA ccnv ccom wss cA vu
    cv ccom cid cE cres wss vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv
    cA ccnv wss cA vu cv ccom cA cA ccnv ccom wss vu cv cA ccnv wss vu cv cA
    ccnv cdm wfn simpl vu cv cA ccnv cA coss2 syl cA cA ccnv ccom cid cE cres
    cA vu cv ccom cE cE cA wfo cA cA ccnv ccom cid cE cres wceq
    gd-endofunction-choice-section.surjective cE cE cA fococnv2 ax-mp
    sseq2i sylib vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cA vu cv ccom wfun
    cid cE cres wfun cA vu cv ccom cdm cid cE cres cdm wceq w3a cA vu cv ccom
    cid cE cres wceq cA vu cv ccom cid cE cres wss wb vu cv cA ccnv wss vu cv
    cA ccnv cdm wfn wa cA vu cv ccom wfun cid cE cres wfun cA vu cv ccom cdm
    cid cE cres cdm wceq vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cE cE cA
    vu cv ccom wf cA vu cv ccom wfun vu cv cA ccnv wss vu cv cA ccnv cdm wfn
    wa cE cE cA wf cE cE vu cv wf wa cE cE cA vu cv ccom wf vu cv cA ccnv wss
    vu cv cA ccnv cdm wfn wa cE cE cA wf cE cE vu cv wf cE cE cA wf vu cv cA
    ccnv wss vu cv cA ccnv cdm wfn wa cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp a1i vu
    cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu cv crn cE wss wa
    cE cE vu cv wf vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu
    cv crn cE wss vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cA ccnv cdm
    wfn vu cv cE wfn vu cv cA ccnv wss vu cv cA ccnv cdm wfn simpr cA ccnv cdm
    cE vu cv cA ccnv cdm cA crn cE cA crn cA ccnv cdm cA df-rn eqcomi cE cE cA
    wfo cA crn cE wceq gd-endofunction-choice-section.surjective cE cE
    cA forn ax-mp eqtri fneq2i sylib vu cv cA ccnv wss vu cv cA ccnv cdm wfn
    wa vu cv crn cA ccnv crn wss vu cv crn cE wss vu cv cA ccnv wss vu cv cA
    ccnv cdm wfn wa vu cv cA ccnv wss vu cv crn cA ccnv crn wss vu cv cA ccnv
    wss vu cv cA ccnv cdm wfn simpl vu cv cA ccnv rnss syl cA ccnv crn cE vu
    cv crn cA ccnv crn cA cdm cE cA rncnv cE cE cA cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp fdmi
    eqtri sseq2i sylib jca cE cE vu cv df-f sylibr jca cE cE cE cA vu cv fco
    syl cE cE cA vu cv ccom ffun syl cid cE cres wfun vu cv cA ccnv wss vu cv
    cA ccnv cdm wfn wa cE cE cid cE cres wf cid cE cres wfun cE cE cid cE cres
    wf1o cE cE cid cE cres wf cE f1oi cE cE cid cE cres f1of ax-mp cE cE cid
    cE cres ffun ax-mp a1i vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cA vu cv
    ccom cdm cE cid cE cres cdm vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cE
    cE cA vu cv ccom wf cA vu cv ccom cdm cE wceq vu cv cA ccnv wss vu cv cA
    ccnv cdm wfn wa cE cE cA wf cE cE vu cv wf wa cE cE cA vu cv ccom wf vu cv
    cA ccnv wss vu cv cA ccnv cdm wfn wa cE cE cA wf cE cE vu cv wf cE cE cA
    wf vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp a1i vu
    cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu cv crn cE wss wa
    cE cE vu cv wf vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cE wfn vu
    cv crn cE wss vu cv cA ccnv wss vu cv cA ccnv cdm wfn wa vu cv cA ccnv cdm
    wfn vu cv cE wfn vu cv cA ccnv wss vu cv cA ccnv cdm wfn simpr cA ccnv cdm
    cE vu cv cA ccnv cdm cA crn cE cA crn cA ccnv cdm cA df-rn eqcomi cE cE cA
    wfo cA crn cE wceq gd-endofunction-choice-section.surjective cE cE
    cA forn ax-mp eqtri fneq2i sylib vu cv cA ccnv wss vu cv cA ccnv cdm wfn
    wa vu cv crn cA ccnv crn wss vu cv crn cE wss vu cv cA ccnv wss vu cv cA
    ccnv cdm wfn wa vu cv cA ccnv wss vu cv crn cA ccnv crn wss vu cv cA ccnv
    wss vu cv cA ccnv cdm wfn simpl vu cv cA ccnv rnss syl cA ccnv crn cE vu
    cv crn cA ccnv crn cA cdm cE cA rncnv cE cE cA cE cE cA wfo cE cE cA wf
    gd-endofunction-choice-section.surjective cE cE cA fof ax-mp fdmi
    eqtri sseq2i sylib jca cE cE vu cv df-f sylibr jca cE cE cE cA vu cv fco
    syl cE cE cA vu cv ccom fdm syl cid cE cres cdm cE wceq vu cv cA ccnv wss
    vu cv cA ccnv cdm wfn wa cE cE cid cE cres cE cE cid cE cres wf1o cE cE
    cid cE cres wf cE f1oi cE cE cid cE cres f1of ax-mp fdmi a1i eqtr4d 3jca
    cA vu cv ccom cid cE cres funsseq syl mpbird eqtrd jca cA cE cE cmap co vu
    cv cid cE cres cG df-gd-rightinv sylibr
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  $d x y r u $.
  $d r A $.
  $d r E $.
  $d r G $.
  gd-endofunction-surjective-has-right.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-surjective-has-right.set $e |- E e. _V $.
  gd-endofunction-surjective-has-right.surjective $e |- A : E -onto-> E $.
  gd-endofunction-surjective-has-right $p |- E. u e. ( E ^m E )
    GodRightInv ( u , A , ( _I |` E ) , G , ( E ^m E ) ) $=
    vr cv cA ccnv wss vr cv cA ccnv cdm wfn wa vr wex cA cE cE cmap co vu cv
    cid cE cres cG wgd-rightinv vu cE cE cmap co wrex cA ccnv cvv wcel vr cv
    cA ccnv wss vr cv cA ccnv cdm wfn wa vr wex cA cvv wcel cA ccnv cvv wcel
    cE cE cA wf cE cvv wcel cE cvv wcel cA cvv wcel cE cE cA wfo cE cE cA wf
    gd-endofunction-surjective-has-right.surjective cE cE cA fof ax-mp
    gd-endofunction-surjective-has-right.set
    gd-endofunction-surjective-has-right.set cE cE cA cvv cvv fex2 mp3an
    cA cvv cnvexg ax-mp cvv cA ccnv vr ac7g ax-mp vr cv cA ccnv wss vr cv cA
    ccnv cdm wfn wa cA cE cE cmap co vu cv cid cE cres cG wgd-rightinv vu cE
    cE cmap co wrex vr vr cv cA ccnv wss vr cv cA ccnv cdm wfn wa cA cE cE
    cmap co vu cv cid cE cres cG wgd-rightinv cA cE cE cmap co vr cv cid cE
    cres cG wgd-rightinv vu vr cv cE cE cmap co vu cv vr cv wceq vu cv cE cE
    cmap co wcel cA vu cv cG co cid cE cres wceq wa vr cv cE cE cmap co wcel
    cA vr cv cG co cid cE cres wceq wa cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv cA cE cE cmap co vr cv cid cE cres cG wgd-rightinv vu cv vr
    cv wceq vu cv cE cE cmap co wcel vr cv cE cE cmap co wcel cA vu cv cG co
    cid cE cres wceq cA vr cv cG co cid cE cres wceq vu cv vr cv cE cE cmap co
    eleq1 vu cv vr cv wceq cA vu cv cG co cA vr cv cG co cid cE cres vu cv vr
    cv cA cG oveq2 eqeq1d anbi12d cA cE cE cmap co vu cv cid cE cres cG
    wgd-rightinv vu cv cE cE cmap co wcel cA vu cv cG co cid cE cres wceq wa
    wb vu cv vr cv wceq cA cE cE cmap co vu cv cid cE cres cG df-gd-rightinv
    a1i cA cE cE cmap co vr cv cid cE cres cG wgd-rightinv vr cv cE cE cmap co
    wcel cA vr cv cG co cid cE cres wceq wa wb vu cv vr cv wceq cA cE cE cmap
    co vr cv cid cE cres cG df-gd-rightinv a1i 3bitr4d vr cv cA ccnv wss vr cv
    cA ccnv cdm wfn wa cA cE cE cmap co vr cv cid cE cres cG wgd-rightinv vr
    cv cE cE cmap co wcel vx vy vr cA cE cG
    gd-endofunction-surjective-has-right.graph
    gd-endofunction-surjective-has-right.set
    gd-endofunction-surjective-has-right.surjective
    gd-endofunction-choice-section cA cE cE cmap co vr cv cid cE cres cG
    wgd-rightinv vr cv cE cE cmap co wcel cA vr cv cG co cid cE cres wceq cA
    cE cE cmap co vr cv cid cE cres cG df-gd-rightinv simplbi syl vx vy vr cA
    cE cG gd-endofunction-surjective-has-right.graph
    gd-endofunction-surjective-has-right.set
    gd-endofunction-surjective-has-right.surjective
    gd-endofunction-choice-section rspcedvdw exlimiv ax-mp
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  $d x y u s $.
  $d s E $.
  $d s A $.
  $d s G $.
  gd-endofunction-invertible-implies-bijective.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-invertible-implies-bijective.set $e |- E e. _V $.
  gd-endofunction-invertible-implies-bijective.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-invertible-implies-bijective $p |- ( GodInvertible ( A , (
    _I |` E ) , G , ( E ^m E ) ) -> A : E -1-1-onto-> E ) $=
    cA cE cE cmap co cid cE cres cG wgd-invertible cE cE cA wf1 cE cE cA wfo
    wa cE cE cA wf1o cA cE cE cmap co cid cE cres cG wgd-invertible cE cE cA
    wf1 cE cE cA wfo cA cE cE cmap co cid cE cres cG wgd-invertible cA cE cE
    cmap co vu cv cid cE cres cG wgd-leftinv vu cE cE cmap co wrex cE cE cA
    wf1 cA cE cE cmap co cid cE cres cG wgd-invertible cA cE cE cmap co vu cv
    cid cE cres cG wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv
    cid cE cres cG wgd-rightinv vs cE cE cmap co wrex wa cA cE cE cmap co vu
    cv cid cE cres cG wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co cid
    cE cres cG wgd-invertible cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE cres cG
    wgd-rightinv vs cE cE cmap co wrex wa vs vu cA cE cE cmap co cid cE cres
    cG vx vy cE cG gd-endofunction-invertible-implies-bijective.set
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-compose-assoc vx vy cE cG
    gd-endofunction-invertible-implies-bijective.set
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-compose-neutral
    gd-endofunction-invertible-implies-bijective.endomap
    gd-invertible-iff-sides biimpi cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE cres cG
    wgd-rightinv vs cE cE cmap co wrex simpl syl vx vy vu cA cE cG
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-invertible-implies-bijective.endomap
    gd-endofunction-left-implies-injective syl cA cE cE cmap co cid cE cres cG
    wgd-invertible cA cE cE cmap co vs cv cid cE cres cG wgd-rightinv vs cE cE
    cmap co wrex cE cE cA wfo cA cE cE cmap co cid cE cres cG wgd-invertible
    cA cE cE cmap co vu cv cid cE cres cG wgd-leftinv vu cE cE cmap co wrex cA
    cE cE cmap co vs cv cid cE cres cG wgd-rightinv vs cE cE cmap co wrex wa
    cA cE cE cmap co vs cv cid cE cres cG wgd-rightinv vs cE cE cmap co wrex
    cA cE cE cmap co cid cE cres cG wgd-invertible cA cE cE cmap co vu cv cid
    cE cres cG wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE
    cres cG wgd-rightinv vs cE cE cmap co wrex wa vs vu cA cE cE cmap co cid
    cE cres cG vx vy cE cG gd-endofunction-invertible-implies-bijective.set
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-compose-assoc vx vy cE cG
    gd-endofunction-invertible-implies-bijective.set
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-compose-neutral
    gd-endofunction-invertible-implies-bijective.endomap
    gd-invertible-iff-sides biimpi cA cE cE cmap co vu cv cid cE cres cG
    wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE cres cG
    wgd-rightinv vs cE cE cmap co wrex simpr syl vx vy vs cA cE cG
    gd-endofunction-invertible-implies-bijective.graph
    gd-endofunction-invertible-implies-bijective.endomap
    gd-endofunction-right-implies-surjective syl jca cE cE cA df-f1o sylibr
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u $.
  $d x y u E $.
  $d x y u A $.
  $d x y u G $.
  $d x y u s $.
  $d s E $.
  $d s A $.
  $d s G $.
  gd-endofunction-bijective-is-invertible.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-bijective-is-invertible.set $e |- E e. _V $.
  gd-endofunction-bijective-is-invertible.bijective $e |- A : E -1-1-onto-> E $.
  gd-endofunction-bijective-is-invertible $p |- GodInvertible ( A , ( _I |` E
    ) , G , ( E ^m E ) ) $=
    cA cE cE cmap co cid cE cres cG wgd-invertible cA cE cE cmap co vu cv cid
    cE cres cG wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE
    cres cG wgd-rightinv vs cE cE cmap co wrex wa cA cE cE cmap co vu cv cid
    cE cres cG wgd-leftinv vu cE cE cmap co wrex cA cE cE cmap co vs cv cid cE
    cres cG wgd-rightinv vs cE cE cmap co wrex vx vy vu cA cE cG
    gd-endofunction-bijective-is-invertible.graph
    gd-endofunction-bijective-is-invertible.set cE cE cA wf1o cE cE cA wf1
    gd-endofunction-bijective-is-invertible.bijective cE cE cA f1of1 ax-mp
    gd-endofunction-injective-has-left vx vy vs cA cE cG
    gd-endofunction-bijective-is-invertible.graph
    gd-endofunction-bijective-is-invertible.set cE cE cA wf1o cE cE cA wfo
    gd-endofunction-bijective-is-invertible.bijective cE cE cA f1ofo ax-mp
    gd-endofunction-surjective-has-right pm3.2i vs vu cA cE cE cmap co
    cid cE cres cG vx vy cE cG gd-endofunction-bijective-is-invertible.set
    gd-endofunction-bijective-is-invertible.graph
    gd-endofunction-compose-assoc vx vy cE cG
    gd-endofunction-bijective-is-invertible.set
    gd-endofunction-bijective-is-invertible.graph
    gd-endofunction-compose-neutral cA cE cE cmap co wcel cE cE cA wf cE cE cA
    wf1o cE cE cA wf gd-endofunction-bijective-is-invertible.bijective cE cE
    cA f1of ax-mp cE cE cA gd-endofunction-bijective-is-invertible.set
    gd-endofunction-bijective-is-invertible.set elmap mpbir
    gd-invertible-iff-sides mpbir
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y $.
  $d x y E $.
  $d x y A $.
  gd-endofunction-inverse-is-converse.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-inverse-is-converse.set $e |- E e. _V $.
  gd-endofunction-inverse-is-converse.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-inverse-is-converse.bijective $e |- A : E -1-1-onto-> E $.
  gd-endofunction-inverse-is-converse.inverse $e |- GodInv ( U , A , ( _I |` E ) , G , ( E ^m E ) ) $.
  gd-endofunction-inverse-is-converse $p |- `' A = U $=
    cA cE cE cmap co cA ccnv cid cE cres cG cU vx vy cE cG
    gd-endofunction-inverse-is-converse.set
    gd-endofunction-inverse-is-converse.graph gd-endofunction-compose-assoc vx
    vy cE cG gd-endofunction-inverse-is-converse.set
    gd-endofunction-inverse-is-converse.graph gd-endofunction-compose-neutral
    gd-endofunction-inverse-is-converse.endomap cA cE cE cmap co cU cid cE
    cres cG wgd-leftinv cA cE cE cmap co cU cid cE cres cG wgd-rightinv cA cE
    cE cmap co cU cid cE cres cG wgd-inv cA cE cE cmap co cU cid cE cres cG
    wgd-leftinv cA cE cE cmap co cU cid cE cres cG wgd-rightinv wa
    gd-endofunction-inverse-is-converse.inverse cA cE cE cmap co cU cid cE
    cres cG df-gd-inv mpbi simpli cA cE cE cmap co cA ccnv cid cE cres cG
    wgd-leftinv cA cE cE cmap co cA ccnv cid cE cres cG wgd-rightinv cA cE cE
    cmap co cA ccnv cid cE cres cG wgd-inv cA cE cE cmap co cA ccnv cid cE
    cres cG wgd-leftinv cA cE cE cmap co cA ccnv cid cE cres cG wgd-rightinv
    wa vx vy cA cE cG gd-endofunction-inverse-is-converse.set
    gd-endofunction-inverse-is-converse.graph
    gd-endofunction-inverse-is-converse.bijective
    gd-endofunction-bijection-converse-reflection cA cE cE cmap co cA ccnv cid
    cE cres cG df-gd-inv mpbi simpri gd-reflections-equal
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y $.
  $d x y E $.
  $d x y A $.
  $d x y U $.
  gd-endofunction-left-reflection-condition.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-left-reflection-condition.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-left-reflection-condition $p |- ( GodLeftInv ( U , A , ( _I
    |` E ) , G , ( E ^m E ) ) <-> ( U e. ( E ^m E ) /\ ( U o. A ) = ( _I |` E
    ) ) ) $=
    cA cE cE cmap co cU cid cE cres cG wgd-leftinv cU cE cE cmap co wcel cU cA
    ccom cid cE cres wceq wa cA cE cE cmap co cU cid cE cres cG wgd-leftinv cU
    cE cE cmap co wcel cU cA ccom cid cE cres wceq cA cE cE cmap co cU cid cE
    cres cG wgd-leftinv cU cE cE cmap co wcel cU cA cG co cid cE cres wceq cA
    cE cE cmap co cU cid cE cres cG df-gd-leftinv simplbi cA cE cE cmap co cU
    cid cE cres cG wgd-leftinv cU cA cG co cU cA ccom cid cE cres cA cE cE
    cmap co cU cid cE cres cG wgd-leftinv cU cE cE cmap co wcel cA cE cE cmap
    co wcel wa cU cA cG co cU cA ccom wceq cA cE cE cmap co cU cid cE cres cG
    wgd-leftinv cU cE cE cmap co wcel cA cE cE cmap co wcel cA cE cE cmap co
    cU cid cE cres cG wgd-leftinv cU cE cE cmap co wcel cU cA cG co cid cE
    cres wceq cA cE cE cmap co cU cid cE cres cG df-gd-leftinv simplbi cA cE
    cE cmap co wcel cA cE cE cmap co cU cid cE cres cG wgd-leftinv
    gd-endofunction-left-reflection-condition.endomap a1i jca vx vy cU cA cE
    cG gd-endofunction-left-reflection-condition.graph
    gd-endofunction-compose-value syl cA cE cE cmap co cU cid cE cres cG
    wgd-leftinv cU cE cE cmap co wcel cU cA cG co cid cE cres wceq cA cE cE
    cmap co cU cid cE cres cG df-gd-leftinv simprbi eqtr3d jca cU cE cE cmap
    co wcel cU cA ccom cid cE cres wceq wa cU cE cE cmap co wcel cU cA cG co
    cid cE cres wceq wa cA cE cE cmap co cU cid cE cres cG wgd-leftinv cU cE
    cE cmap co wcel cU cA ccom cid cE cres wceq wa cU cE cE cmap co wcel cU cA
    cG co cid cE cres wceq cU cE cE cmap co wcel cU cA ccom cid cE cres wceq
    simpl cU cE cE cmap co wcel cU cA ccom cid cE cres wceq wa cU cA cG co cU
    cA ccom cid cE cres cU cE cE cmap co wcel cU cA ccom cid cE cres wceq wa
    cU cE cE cmap co wcel cA cE cE cmap co wcel wa cU cA cG co cU cA ccom wceq
    cU cE cE cmap co wcel cU cA ccom cid cE cres wceq wa cU cE cE cmap co wcel
    cA cE cE cmap co wcel cU cE cE cmap co wcel cU cA ccom cid cE cres wceq
    simpl cA cE cE cmap co wcel cU cE cE cmap co wcel cU cA ccom cid cE cres
    wceq wa gd-endofunction-left-reflection-condition.endomap a1i jca vx vy cU
    cA cE cG gd-endofunction-left-reflection-condition.graph
    gd-endofunction-compose-value syl cU cE cE cmap co wcel cU cA ccom cid cE
    cres wceq simpr eqtrd jca cA cE cE cmap co cU cid cE cres cG df-gd-leftinv
    sylibr impbii
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y $.
  $d x y E $.
  $d x y A $.
  $d x y U $.
  gd-endofunction-right-reflection-condition.graph $e |- G = ( x e. ( E ^m E ) , y e. ( E ^m E ) |-> ( x o. y ) ) $.
  gd-endofunction-right-reflection-condition.endomap $e |- A e. ( E ^m E ) $.
  gd-endofunction-right-reflection-condition $p |- ( GodRightInv ( U , A , (
    _I |` E ) , G , ( E ^m E ) ) <-> ( U e. ( E ^m E ) /\ ( A o. U ) = ( _I |`
    E ) ) ) $=
    cA cE cE cmap co cU cid cE cres cG wgd-rightinv cU cE cE cmap co wcel cA
    cU ccom cid cE cres wceq wa cA cE cE cmap co cU cid cE cres cG
    wgd-rightinv cU cE cE cmap co wcel cA cU ccom cid cE cres wceq cA cE cE
    cmap co cU cid cE cres cG wgd-rightinv cU cE cE cmap co wcel cA cU cG co
    cid cE cres wceq cA cE cE cmap co cU cid cE cres cG df-gd-rightinv simplbi
    cA cE cE cmap co cU cid cE cres cG wgd-rightinv cA cU cG co cA cU ccom cid
    cE cres cA cE cE cmap co cU cid cE cres cG wgd-rightinv cA cE cE cmap co
    wcel cU cE cE cmap co wcel wa cA cU cG co cA cU ccom wceq cA cE cE cmap co
    cU cid cE cres cG wgd-rightinv cA cE cE cmap co wcel cU cE cE cmap co wcel
    cA cE cE cmap co wcel cA cE cE cmap co cU cid cE cres cG wgd-rightinv
    gd-endofunction-right-reflection-condition.endomap a1i cA cE cE cmap co cU
    cid cE cres cG wgd-rightinv cU cE cE cmap co wcel cA cU cG co cid cE cres
    wceq cA cE cE cmap co cU cid cE cres cG df-gd-rightinv simplbi jca vx vy
    cA cU cE cG gd-endofunction-right-reflection-condition.graph
    gd-endofunction-compose-value syl cA cE cE cmap co cU cid cE cres cG
    wgd-rightinv cU cE cE cmap co wcel cA cU cG co cid cE cres wceq cA cE cE
    cmap co cU cid cE cres cG df-gd-rightinv simprbi eqtr3d jca cU cE cE cmap
    co wcel cA cU ccom cid cE cres wceq wa cU cE cE cmap co wcel cA cU cG co
    cid cE cres wceq wa cA cE cE cmap co cU cid cE cres cG wgd-rightinv cU cE
    cE cmap co wcel cA cU ccom cid cE cres wceq wa cU cE cE cmap co wcel cA cU
    cG co cid cE cres wceq cU cE cE cmap co wcel cA cU ccom cid cE cres wceq
    simpl cU cE cE cmap co wcel cA cU ccom cid cE cres wceq wa cA cU cG co cA
    cU ccom cid cE cres cU cE cE cmap co wcel cA cU ccom cid cE cres wceq wa
    cA cE cE cmap co wcel cU cE cE cmap co wcel wa cA cU cG co cA cU ccom wceq
    cU cE cE cmap co wcel cA cU ccom cid cE cres wceq wa cA cE cE cmap co wcel
    cU cE cE cmap co wcel cA cE cE cmap co wcel cU cE cE cmap co wcel cA cU
    ccom cid cE cres wceq wa
    gd-endofunction-right-reflection-condition.endomap a1i cU cE cE cmap co
    wcel cA cU ccom cid cE cres wceq simpl jca vx vy cA cU cE cG
    gd-endofunction-right-reflection-condition.graph
    gd-endofunction-compose-value syl cU cE cE cmap co wcel cA cU ccom cid cE
    cres wceq simpr eqtrd jca cA cE cE cmap co cU cid cE cres cG
    df-gd-rightinv sylibr impbii
  $.
$}

${
  $( GOD1TEXT:13133:13917 Doubling has a left inverse given by halving on the even elements. $)
  $d x y w $.
  gd-doubling-has-halving-left-inverse $p |- GodLeftInv ( ( w e. NN0 |-> if (
    2 || w , ( w / 2 ) , 0 ) ) , ( w e. NN0 |-> ( 2 x. w ) ) , ( _I |` NN0 ) ,
    ( x e. ( NN0 ^m NN0 ) , y e. ( NN0 ^m NN0 ) |-> ( x o. y ) ) , ( NN0 ^m
    NN0 ) ) $=
    vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo wgd-leftinv vw cn0 c2 vw cv cdvds wbr vw cv c2
    cdiv co cc0 cif cmpt cn0 cn0 cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv
    c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres
    wceq wa vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0
    cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw
    cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres wceq vw cn0 c2 vw cv cdvds wbr
    vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co wcel vw cn0 cefmnd
    cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv
    c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0 cefmnd cfv c0g cfv cn0
    cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw
    cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2 vw cv cdvds wbr vw cv c2
    cdiv co cc0 cif cmpt eqid smndex2hbas cn0 cefmnd cfv cbs cfv cn0 cn0 cmap
    co vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cefmnd
    cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid
    efmndbas eleq2i mpbi vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif
    cmpt vw cn0 c2 vw cv cmul co cmpt ccom cn0 cefmnd cfv c0g cfv cid cn0 cres
    vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0 cefmnd cfv
    c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g
    cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2 vw cv cdvds wbr
    vw cv c2 cdiv co cc0 cif cmpt eqid smndex2dlinvh cn0 cvv wcel cid cn0 cres
    cn0 cefmnd cfv c0g cfv wceq nn0ex cn0 cn0 cefmnd cfv cvv cn0 cefmnd cfv
    eqid efmndid ax-mp eqtr4i pm3.2i vx vy vw cn0 c2 vw cv cmul co cmpt vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 vx vy cn0 cn0 cmap co
    cn0 cn0 cmap co vx cv vy cv ccom cmpo vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo eqid vw cn0 c2 vw cv cmul co cmpt cn0 cefmnd cfv
    cbs cfv wcel vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co wcel vw cn0
    cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt cn0 cefmnd cfv cn0 cefmnd
    cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0 cefmnd cfv
    c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid smndex2dbas cn0 cefmnd cfv
    cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cefmnd cfv
    cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid
    efmndbas eleq2i mpbi gd-endofunction-left-reflection-condition mpbir
  $.
$}
${
  $( GOD1TEXT:13133:13917 The same composition exhibits a right inverse of the halving map. $)
  $d x y w $.
  gd-halving-has-doubling-right-inverse $p |- GodRightInv ( ( w e. NN0 |-> ( 2
    x. w ) ) , ( w e. NN0 |-> if ( 2 || w , ( w / 2 ) , 0 ) ) , ( _I |` NN0 )
    , ( x e. ( NN0 ^m NN0 ) , y e. ( NN0 ^m NN0 ) |-> ( x o. y ) ) , ( NN0 ^m
    NN0 ) ) $=
    vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vw
    cn0 c2 vw cv cmul co cmpt cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo wgd-rightinv vw cn0 c2 vw cv cmul co cmpt cn0 cn0
    cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw
    cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres wceq wa vw cn0 c2 vw cv cmul
    co cmpt cn0 cn0 cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co
    cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres wceq vw cn0 c2
    vw cv cmul co cmpt cn0 cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv cmul co
    cmpt cn0 cn0 cmap co wcel vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul
    co cmpt cn0 cefmnd cfv cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul
    co cmpt eqid smndex2dbas cn0 cefmnd cfv cbs cfv cn0 cn0 cmap co vw cn0 c2
    vw cv cmul co cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd
    cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt ccom
    cn0 cefmnd cfv c0g cfv cid cn0 cres vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw
    cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt
    cn0 cefmnd cfv cc0 cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd
    cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt
    eqid 0nn0 vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt eqid
    smndex2dlinvh cn0 cvv wcel cid cn0 cres cn0 cefmnd cfv c0g cfv wceq nn0ex
    cn0 cn0 cefmnd cfv cvv cn0 cefmnd cfv eqid efmndid ax-mp eqtr4i pm3.2i vx
    vy vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv
    cmul co cmpt cn0 vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom
    cmpo vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo eqid vw
    cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cbs
    cfv wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0
    cmap co wcel vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0
    cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0
    cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt eqid smndex2hbas cn0 cefmnd
    cfv cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi
    gd-endofunction-right-reflection-condition mpbir
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d w u $.
  gd-doubling-composition-not-identity $p |- ( u e. ( NN0 ^m NN0 ) -> -. ( ( w
    e. NN0 |-> ( 2 x. w ) ) o. u ) = ( _I |` NN0 ) ) $=
    vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom
    cn0 cefmnd cfv c0g cfv wne vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres wne vu cv cn0 cn0 cmap co wcel vu cv cn0 cefmnd cfv cbs cfv wcel vw
    cn0 c2 vw cv cmul co cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cv cn0
    cefmnd cfv cbs cfv wcel vu cv cn0 cn0 cmap co wcel cn0 cefmnd cfv cbs cfv
    cn0 cn0 cmap co vu cv cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd
    cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i biimpri vw cn0 c2 vw
    cv cmul co cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cn0 cefmnd cfv
    cbs cfv vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vu cn0
    cefmnd cfv cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs
    cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid
    smndex2dnrinv rspec syl cn0 cefmnd cfv c0g cfv cid cn0 cres vw cn0 c2 vw
    cv cmul co cmpt vu cv ccom cid cn0 cres cn0 cefmnd cfv c0g cfv cn0 cvv
    wcel cid cn0 cres cn0 cefmnd cfv c0g cfv wceq nn0ex cn0 cn0 cefmnd cfv cvv
    cn0 cefmnd cfv eqid efmndid ax-mp eqcomi neeq2i sylib neneqd
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u w $.
  gd-doubling-has-no-right-inverse $p |- -. E. u e. ( NN0 ^m NN0 ) GodRightInv
    ( u , ( w e. NN0 |-> ( 2 x. w ) ) , ( _I |` NN0 ) , ( x e. ( NN0 ^m NN0 )
    , y e. ( NN0 ^m NN0 ) |-> ( x o. y ) ) , ( NN0 ^m NN0 ) ) $=
    vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0
    cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv wn vu cn0
    cn0 cmap co wral vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vu cv cid
    cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-rightinv vu cn0 cn0 cmap co wrex wn vw cn0 c2 vw cv cmul co cmpt cn0
    cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv
    vy cv ccom cmpo wgd-rightinv wn vu cn0 cn0 cmap co vw cn0 c2 vw cv cmul co
    cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo wgd-rightinv vw cn0 c2 vw cv cmul co cmpt vu cv
    ccom cid cn0 cres wceq vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vu cv
    cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-rightinv vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv
    ccom cid cn0 cres wceq wa vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres wceq vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vu cv cid cn0 cres
    vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv
    vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres wceq wa vx vy vw cn0 c2 vw cv cmul co cmpt vu cv cn0 vx vy cn0 cn0
    cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo vx vy cn0 cn0 cmap co cn0
    cn0 cmap co vx cv vy cv ccom cmpo eqid vw cn0 c2 vw cv cmul co cmpt cn0
    cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co wcel
    vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt cn0 cefmnd cfv cn0
    cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0
    cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid smndex2dbas cn0
    cefmnd cfv cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv cmul co cmpt cn0 cn0
    cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs
    cfv eqid efmndbas eleq2i mpbi gd-endofunction-right-reflection-condition
    biimpi vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom
    cid cn0 cres wceq simpr syl vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co
    vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom
    cmpo wgd-rightinv vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt
    vu cv ccom cid cn0 cres wceq wn vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap
    co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv
    ccom cmpo wgd-rightinv vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co
    cmpt vu cv ccom cid cn0 cres wceq wa vu cv cn0 cn0 cmap co wcel vw cn0 c2
    vw cv cmul co cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap
    co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv vu cv cn0 cn0 cmap
    co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0 cres wceq wa vx vy
    vw cn0 c2 vw cv cmul co cmpt vu cv cn0 vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv
    ccom cmpo eqid vw cn0 c2 vw cv cmul co cmpt cn0 cefmnd cfv cbs cfv wcel vw
    cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co wcel vw cn0 cefmnd cfv cbs cfv
    vw cn0 c2 vw cv cmul co cmpt cn0 cefmnd cfv cn0 cefmnd cfv c0g cfv cn0
    cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw
    cn0 c2 vw cv cmul co cmpt eqid smndex2dbas cn0 cefmnd cfv cbs cfv cn0 cn0
    cmap co vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd
    cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi
    gd-endofunction-right-reflection-condition biimpi vu cv cn0 cn0 cmap co
    wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0 cres wceq simpl syl
    vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres vu cv cn0 cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom
    cn0 cefmnd cfv c0g cfv wne vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0
    cres wne vu cv cn0 cn0 cmap co wcel vu cv cn0 cefmnd cfv cbs cfv wcel vw
    cn0 c2 vw cv cmul co cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cv cn0
    cefmnd cfv cbs cfv wcel vu cv cn0 cn0 cmap co wcel cn0 cefmnd cfv cbs cfv
    cn0 cn0 cmap co vu cv cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd
    cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i biimpri vw cn0 c2 vw
    cv cmul co cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cn0 cefmnd cfv
    cbs cfv vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vu cn0
    cefmnd cfv cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs
    cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid
    smndex2dnrinv rspec syl cn0 cefmnd cfv c0g cfv cid cn0 cres vw cn0 c2 vw
    cv cmul co cmpt vu cv ccom cid cn0 cres cn0 cefmnd cfv c0g cfv cn0 cvv
    wcel cid cn0 cres cn0 cefmnd cfv c0g cfv wceq nn0ex cn0 cn0 cefmnd cfv cvv
    cn0 cefmnd cfv eqid efmndid ax-mp eqcomi neeq2i sylib neneqd syl pm2.65i
    rgenw vw cn0 c2 vw cv cmul co cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx
    vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv vu
    cn0 cn0 cmap co ralnex mpbi
  $.
$}
${
  $( GOD1TEXT:13133:13917 $)
  $d x y u w $.
  gd-halving-has-no-left-inverse $p |- -. E. u e. ( NN0 ^m NN0 ) GodLeftInv (
    u , ( w e. NN0 |-> if ( 2 || w , ( w / 2 ) , 0 ) ) , ( _I |` NN0 ) , ( x
    e. ( NN0 ^m NN0 ) , y e. ( NN0 ^m NN0 ) |-> ( x o. y ) ) , ( NN0 ^m NN0 )
    ) $=
    vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu
    cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom
    cmpo wgd-leftinv wn vu cn0 cn0 cmap co wral vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0
    cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vu cn0 cn0
    cmap co wrex wn vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt
    cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co
    vx cv vy cv ccom cmpo wgd-leftinv wn vu cn0 cn0 cmap co vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres
    vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vw
    cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt ccom cid cn0 cres wceq vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co
    cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0
    cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vw cn0 c2 vw cv cmul co cmpt
    vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom vu cv vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid
    cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv vw cn0 c2 vw cv cmul co cmpt vu cv vw cn0 c2 vw cv cdvds wbr
    vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co
    cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0
    cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres vx vy cn0
    cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vw cn0 c2 vw
    cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vw cn0 c2 vw cv
    cmul co cmpt cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy
    cv ccom cmpo wgd-rightinv wa vw cn0 c2 vw cv cmul co cmpt vu cv wceq vw
    cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv
    cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0
    cn0 cmap co vu cv cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv
    vy cv ccom cmpo wgd-leftinv vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt cn0 cn0 cmap co vw cn0 c2 vw cv cmul co cmpt cid cn0 cres vx vy
    cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid
    cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv id vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0
    cn0 cmap co vw cn0 c2 vw cv cmul co cmpt cid cn0 cres vx vy cn0 cn0 cmap
    co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-rightinv vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres
    vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vw
    cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vw
    cn0 c2 vw cv cmul co cmpt cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo wgd-rightinv vw cn0 c2 vw cv cmul co cmpt cn0 cn0
    cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw
    cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres wceq wa vw cn0 c2 vw cv cmul
    co cmpt cn0 cn0 cmap co wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co
    cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt ccom cid cn0 cres wceq vw cn0 c2
    vw cv cmul co cmpt cn0 cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv cmul co
    cmpt cn0 cn0 cmap co wcel vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul
    co cmpt cn0 cefmnd cfv cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul
    co cmpt eqid smndex2dbas cn0 cefmnd cfv cbs cfv cn0 cn0 cmap co vw cn0 c2
    vw cv cmul co cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd
    cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt ccom
    cn0 cefmnd cfv c0g cfv cid cn0 cres vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw
    cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt
    cn0 cefmnd cfv cc0 cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd
    cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt
    eqid 0nn0 vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt eqid
    smndex2dlinvh cn0 cvv wcel cid cn0 cres cn0 cefmnd cfv c0g cfv wceq nn0ex
    cn0 cn0 cefmnd cfv cvv cn0 cefmnd cfv eqid efmndid ax-mp eqtr4i pm3.2i vx
    vy vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv
    cmul co cmpt cn0 vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom
    cmpo vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo eqid vw
    cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cbs
    cfv wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0
    cmap co wcel vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0
    cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0
    cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt eqid smndex2hbas cn0 cefmnd
    cfv cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi
    gd-endofunction-right-reflection-condition mpbir a1i jca vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vw cn0 c2 vw cv
    cmul co cmpt cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy
    cv ccom cmpo vu cv vx vy cn0 nn0ex gd-endofunction-composition-is-assoc vx
    vy cn0 nn0ex gd-endofunction-composition-has-identity vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cbs cfv wcel vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co wcel vw
    cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds
    wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0 cefmnd cfv c0g
    cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv
    eqid vw cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt eqid smndex2hbas cn0 cefmnd cfv cbs cfv cn0 cn0
    cmap co vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0
    cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs
    cfv eqid efmndbas eleq2i mpbi gd-reflections-equal-imp syl coeq1d vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid
    cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv vu cv cn0 cn0 cmap co wcel vu cv vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq wa vu cv vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid
    cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv vu cv cn0 cn0 cmap co wcel vu cv vw cn0 c2 vw cv cdvds wbr vw
    cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq wa vx vy vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vu cv cn0 vx vy cn0 cn0 cmap co
    cn0 cn0 cmap co vx cv vy cv ccom cmpo vx vy cn0 cn0 cmap co cn0 cn0 cmap
    co vx cv vy cv ccom cmpo eqid vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co
    cc0 cif cmpt cn0 cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv cdvds wbr vw cv
    c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co wcel vw cn0 cefmnd cfv cbs cfv vw
    cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt cn0 cefmnd cfv cc0 cn0 cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid cn0 cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul
    co cmpt eqid 0nn0 vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt
    eqid smndex2hbas cn0 cefmnd cfv cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cefmnd cfv cbs cfv cn0
    cefmnd cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid efmndbas eleq2i
    mpbi gd-endofunction-left-reflection-condition biimpi vu cv cn0 cn0 cmap
    co wcel vu cv vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom
    cid cn0 cres wceq simpr syl eqtrd vw cn0 c2 vw cv cmul co cmpt vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq wn vw
    cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv
    cid cn0 cres vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo
    wgd-leftinv vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0
    cn0 cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0 cres wceq
    wn vu cn0 cn0 cmap co wral vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq wn vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cbs cfv
    wcel vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap
    co wcel vw cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cefmnd cfv cc0 cn0
    cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0
    cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid 0nn0 vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt eqid smndex2hbas cn0 cefmnd
    cfv cbs cfv cn0 cn0 cmap co vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid efmndbas eleq2i mpbi vw cn0 c2 vw cv cmul co cmpt
    vu cv ccom cid cn0 cres wceq wn vu cn0 cn0 cmap co vu cv cn0 cn0 cmap co
    wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0 cres vu cv cn0 cn0
    cmap co wcel vw cn0 c2 vw cv cmul co cmpt vu cv ccom cn0 cefmnd cfv c0g
    cfv wne vw cn0 c2 vw cv cmul co cmpt vu cv ccom cid cn0 cres wne vu cv cn0
    cn0 cmap co wcel vu cv cn0 cefmnd cfv cbs cfv wcel vw cn0 c2 vw cv cmul co
    cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cv cn0 cefmnd cfv cbs cfv
    wcel vu cv cn0 cn0 cmap co wcel cn0 cefmnd cfv cbs cfv cn0 cn0 cmap co vu
    cv cn0 cn0 cefmnd cfv cbs cfv cn0 cefmnd cfv cn0 cefmnd cfv eqid cn0
    cefmnd cfv cbs cfv eqid efmndbas eleq2i biimpri vw cn0 c2 vw cv cmul co
    cmpt vu cv ccom cn0 cefmnd cfv c0g cfv wne vu cn0 cefmnd cfv cbs cfv vw
    cn0 cefmnd cfv cbs cfv vw cn0 c2 vw cv cmul co cmpt vu cn0 cefmnd cfv cn0
    cefmnd cfv c0g cfv cn0 cefmnd cfv eqid cn0 cefmnd cfv cbs cfv eqid cn0
    cefmnd cfv c0g cfv eqid vw cn0 c2 vw cv cmul co cmpt eqid smndex2dnrinv
    rspec syl cn0 cefmnd cfv c0g cfv cid cn0 cres vw cn0 c2 vw cv cmul co cmpt
    vu cv ccom cid cn0 cres cn0 cefmnd cfv c0g cfv cn0 cvv wcel cid cn0 cres
    cn0 cefmnd cfv c0g cfv wceq nn0ex cn0 cn0 cefmnd cfv cvv cn0 cefmnd cfv
    eqid efmndid ax-mp eqcomi neeq2i sylib neneqd rgen vw cn0 c2 vw cv cdvds
    wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co wcel vw cn0 c2 vw cv
    cmul co cmpt vu cv ccom cid cn0 cres wceq wn vu cn0 cn0 cmap co wral vw
    cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0
    cif cmpt ccom cid cn0 cres wceq wn vw cn0 c2 vw cv cmul co cmpt vu cv ccom
    cid cn0 cres wceq wn vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv cdvds
    wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq wn vu vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt wceq vw cn0 c2 vw cv cmul
    co cmpt vu cv ccom cid cn0 cres wceq vw cn0 c2 vw cv cmul co cmpt vw cn0
    c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres wceq vu
    cv vw cn0 c2 vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt wceq vw cn0 c2
    vw cv cmul co cmpt vu cv ccom vw cn0 c2 vw cv cmul co cmpt vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt ccom cid cn0 cres vu cv vw cn0 c2
    vw cv cdvds wbr vw cv c2 cdiv co cc0 cif cmpt vw cn0 c2 vw cv cmul co cmpt
    coeq2 eqeq1d notbid rspcv imp mp2an a1i pm2.65i rgenw vw cn0 c2 vw cv
    cdvds wbr vw cv c2 cdiv co cc0 cif cmpt cn0 cn0 cmap co vu cv cid cn0 cres
    vx vy cn0 cn0 cmap co cn0 cn0 cmap co vx cv vy cv ccom cmpo wgd-leftinv vu
    cn0 cn0 cmap co ralnex mpbi
  $.
$}
