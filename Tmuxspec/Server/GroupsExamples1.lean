import Tmuxspec.Server.GroupsFixtures

namespace Tmuxspec.Server.Groups.Replay

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

example : scene1.check = true := by decide +kernel

example : scene2.check = true := by decide +kernel

example : scene3.check = true := by decide +kernel

example : scene4.check = true := by decide +kernel

example : scene5.check = true := by decide +kernel

example : scene6.check = true := by decide +kernel

example : scene7.check = true := by decide +kernel

example : scene8.check = true := by decide +kernel

example : scene9.check = true := by decide +kernel

end Tmuxspec.Server.Groups.Replay
