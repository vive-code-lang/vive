/-! Target conditions used in the generated C preprocessor guards. -/
namespace Vive.Core.Native.Target

def boundedCopySpeed :=
  "(defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

def clangX86Speed :=
  "defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

def gccX86Speed :=
  "defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

end Vive.Core.Native.Target
