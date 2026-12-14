import TwoVcGenerated
import MiriTests.Verification.WholeBodyReplay

/-! Safety of the prepared `two` entry under the source runner's `Unit` choice. -/
namespace TwoVc

open Miri.Interpreter Miri.Verification
open MiriTests.Verification.WholeBodyReplay

variable {K U O X Host : Type} [DecidableEq K]
local notation "State" => MachineHooks.State K U
local notation "Config" => ExecutionMachine.Config K U Unit O X Host



end TwoVc
