/* FFmpeg exports av* from libavutil. Its checked adapters' host leaves are private. */
#include "vive_core.h"
#ifdef VIVE_FFMPEG_HOST_HEADER
#define VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#if defined(__ELF__) && defined(__GNUC__)
#pragma GCC visibility push(hidden)
#endif
#include VIVE_FFMPEG_HOST_HEADER
#if defined(__ELF__) && defined(__GNUC__)
#pragma GCC visibility pop
#endif
#undef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#undef VIVE_FFMPEG_HOST_HEADER
#endif
/* HEVC names its reference lists L0 and L1. Keep those macros out of the
 * generated procedure bodies, which use function-local C labels. */
#pragma push_macro("L0")
#pragma push_macro("L1")
#undef L0
#undef L1
#include "checked.h"
#pragma pop_macro("L1")
#pragma pop_macro("L0")
