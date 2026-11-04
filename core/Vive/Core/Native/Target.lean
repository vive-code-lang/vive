/-! Native optimization goals. Instruction selection belongs to the downstream compiler. -/
namespace Vive.Core.Native.Target

def speed := "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

end Vive.Core.Native.Target
