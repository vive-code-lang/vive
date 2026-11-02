/* FFmpeg exports av* from libavutil. Its checked adapters' host leaves are private. */
#include "vive_core.h"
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
#include "checked.h"
