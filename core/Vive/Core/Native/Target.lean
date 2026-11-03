/-! Target conditions used in the generated C preprocessor guards. -/
namespace Vive.Core.Native.Target

def boundedCopySpeed :=
  "(defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

private def clang64Speed (arch : String) :=
  "defined(__clang__) && " ++ arch ++ " && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

def clangX86Speed := clang64Speed "defined(__x86_64__)"

def clangRelocationSpeed :=
  clang64Speed "(defined(__x86_64__) || defined(__aarch64__))"

def gccX86Speed :=
  "defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

end Vive.Core.Native.Target
