import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.RemoteHints
import FormalEVM.ThreePool.Entry

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

theorem remotes : remoteSet code plan := by
  apply remoteSetOf [(true,surplusBody),(false,donationBody)] entries destinations
  · verify_remote_paths
  replay_remote [surplusBody,donationBody,storage,remoteWords,Math.Triple.Fits,Math.Triple.get,
    Pool.surplus,Pool.funds,Assets.read,Assets.balanceOf,each,commit]

end FormalEVM.ThreePool
