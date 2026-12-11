/-! Native optimization goals. Instruction selection belongs to the downstream compiler. -/
namespace Vive.Core.Native.Target

def speed := "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

def finiteFma := speed ++ " && VV_HAS_BUILTIN(__builtin_elementwise_fma) && VV_HAS_BUILTIN(__builtin_reduce_or)"

end Vive.Core.Native.Target
