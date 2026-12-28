module
public import Inc10
@[expose] public section
namespace Bulk.Inc10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

def incidences : List (List Nat) := groups.flatten

theorem flatten_eq : (List.range 1000).map H = incidences := by
  apply eq_of_beq
  decide +kernel

end Bulk.Inc10
