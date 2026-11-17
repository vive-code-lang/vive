/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_SVQ3_STREAM_LOCAL
#include VIVE_SVQ3_STREAM_LOCAL
#else
#include "svq3_stream.h"
#endif
#include "svq3_header_host.h"
#include "svq3_start_host.h"
#include "svq3_frame_host.h"
