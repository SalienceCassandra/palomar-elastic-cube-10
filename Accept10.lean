module
public import Ruling
public import Rules10

@[expose] public section
namespace Bulk.Data10

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem row0 : rulesFrom 10 rules 0 10 = true := by decide +kernel
private theorem row1 : rulesFrom 10 rules 10 10 = true := by decide +kernel
private theorem row2 : rulesFrom 10 rules 20 10 = true := by decide +kernel
private theorem row3 : rulesFrom 10 rules 30 10 = true := by decide +kernel
private theorem row4 : rulesFrom 10 rules 40 10 = true := by decide +kernel
private theorem row5 : rulesFrom 10 rules 50 10 = true := by decide +kernel
private theorem row6 : rulesFrom 10 rules 60 10 = true := by decide +kernel
private theorem row7 : rulesFrom 10 rules 70 10 = true := by decide +kernel
private theorem row8 : rulesFrom 10 rules 80 10 = true := by decide +kernel
private theorem row9 : rulesFrom 10 rules 90 10 = true := by decide +kernel

theorem sound : SoundRules 10 rule :=
  rulesOK_sound (L:=rules) (rulesFrom_append (a:=90) (b:=10) (rulesFrom_append (a:=80) (b:=10) (rulesFrom_append (a:=70) (b:=10) (rulesFrom_append (a:=60) (b:=10) (rulesFrom_append (a:=50) (b:=10) (rulesFrom_append (a:=40) (b:=10) (rulesFrom_append (a:=30) (b:=10) (rulesFrom_append (a:=20) (b:=10) (rulesFrom_append (a:=10) (b:=10) row0 row1) row2) row3) row4) row5) row6) row7) row8) row9)

end Bulk.Data10
