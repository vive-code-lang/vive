/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_DECODER_LOCAL
#include VIVE_AVC_DECODER_LOCAL
#else
#include "vive_avc_decoder.h"
#endif

#include "aux_adapter.h"
#include "flush_adapter.h"
#include "lifecycle_adapter.h"
#include "nals_adapter.h"
#include "output_adapter.h"
#include "packet_adapter.h"
