${ 
  fixture.1 $e |- ph $.
  fixture.2 $e |- ( ph -> ps ) $.
  fixture.3 $e |- ( ps -> ch ) $.
  fixture-chain $p |- ch $=
    wps wch wph wps fixture.1 fixture.2 ax-mp fixture.3 ax-mp $.
$}
fixture-reflex $p |- A = A $= ( eqid ) AB $.
${
  $d x ph $.
  fixture-fresh $p |- ( ph -> A. x ph ) $= wph vx ax-5 $.
$}
$c FixtureImpl $.
wfixture $a wff FixtureImpl ph ps $.
df-fixture $a |- ( FixtureImpl ph ps <-> ( ph -> ps ) ) $.
