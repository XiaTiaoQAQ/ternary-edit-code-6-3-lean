import ExtremalMasks
import CatalogueLogic
namespace TernaryEdit35
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem closed01 : ∀ m ∈ extremalMasks, renameMask 5 0 1 m ∈ extremalMasks := by decide
end TernaryEdit35
