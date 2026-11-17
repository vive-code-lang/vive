/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CuvidCaps {
    AVCodecContext *avctx;
    const CUVIDPARSERPARAMS *parser;
    cudaVideoChromaFormat chroma;
    int width, height, depth;
} CuvidCaps;

static CUVIDDECODECAPS *cuvid_caps_at(CuvidContext *ctx, unsigned row)
{
    CUVIDDECODECAPS *caps[] = { &ctx->caps8, &ctx->caps10, &ctx->caps12 };
    return caps[row];
}

bool ff_vive_cuvid_supported_depth(uint64_t handle, uint64_t row, uint64_t enabled)
{
    CuvidCaps *j = (CuvidCaps *)(uintptr_t)handle;
    cuvid_caps_at(j->avctx->priv_data, row)->bIsSupported = enabled;
    return true;
}

bool ff_vive_cuvid_query_depth(uint64_t handle, uint64_t row, uint64_t *status, uint64_t *accepted,
                               uint64_t *min_w, uint64_t *max_w, uint64_t *min_h, uint64_t *max_h, uint64_t *blocks)
{
    CuvidCaps *j = (CuvidCaps *)(uintptr_t)handle;
    AVCodecContext *avctx = j->avctx;
    CuvidContext *ctx = avctx->priv_data;
    CUVIDDECODECAPS *c = cuvid_caps_at(ctx, row);
    c->eCodecType = j->parser->CodecType; c->eChromaFormat = j->chroma; c->nBitDepthMinus8 = row * 2;
    *status = (int64_t)CHECK_CU(ctx->cvdl->cuvidGetDecoderCaps(c));
    *accepted = c->bIsSupported; *min_w = c->nMinWidth; *max_w = c->nMaxWidth;
    *min_h = c->nMinHeight; *max_h = c->nMaxHeight; *blocks = c->nMaxMBCount;
    return true;
}

bool ff_vive_cuvid_capability_log(uint64_t handle)
{
    CuvidCaps *j = (CuvidCaps *)(uintptr_t)handle;
    av_log(j->avctx, AV_LOG_VERBOSE, "CUVID capabilities for %s:\n", j->avctx->codec->name);
    for (unsigned row = 0; row < 3; row++) {
        CUVIDDECODECAPS *c = cuvid_caps_at(j->avctx->priv_data, row);
        av_log(j->avctx, AV_LOG_VERBOSE, "%u bit: supported: %d, min_width: %d, max_width: %d, min_height: %d, max_height: %d\n",
               8 + 2 * row, c->bIsSupported, c->nMinWidth, c->nMaxWidth, c->nMinHeight, c->nMaxHeight);
    }
    return true;
}

bool ff_vive_cuvid_capability_error(uint64_t handle, uint64_t cause, uint64_t row)
{
    CuvidCaps *j = (CuvidCaps *)(uintptr_t)handle;
    AVCodecContext *avctx = j->avctx;
    CUVIDDECODECAPS *c = cuvid_caps_at(avctx->priv_data, row);
    switch (cause) {
    case 0:
        av_log(avctx, AV_LOG_WARNING, "Used Nvidia driver is too old to perform a capability check.\n");
        av_log(avctx, AV_LOG_WARNING, "The minimum required version is "
#if defined(_WIN32) || defined(__CYGWIN__)
               "378.66"
#else
               "378.13"
#endif
               ". Continuing blind.\n");
        break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Codec %s is not supported with this chroma format.\n", avctx->codec->name); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Bit depth %d with this chroma format is not supported.\n", j->depth); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Video width %d not within range from %d to %d\n", j->width, c->nMinWidth, c->nMaxWidth); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "Video height %d not within range from %d to %d\n", j->height, c->nMinHeight, c->nMaxHeight); break;
    case 6: av_log(avctx, AV_LOG_ERROR, "Video macroblock count %d exceeds maximum of %d\n",
                   (int)(((uint32_t)j->width * j->height) / 256), c->nMaxMBCount); break;
    }
    return true;
}

static int cuvid_test_capabilities(AVCodecContext *avctx, const CUVIDPARSERPARAMS *parser,
                                   int width, int height, int depth, int is422, int is444)
{
    CuvidContext *ctx = avctx->priv_data;
    CuvidCaps j = { .avctx = avctx, .parser = parser, .width = width, .height = height, .depth = depth,
                    .chroma = is444 ? cudaVideoChromaFormat_444 :
#ifdef NVDEC_HAVE_422_SUPPORT
                              is422 ? cudaVideoChromaFormat_422 :
#endif
                              cudaVideoChromaFormat_420 };
    uint64_t result;
    av_assert0(vive_cuvid_probe((uintptr_t)&j, !!ctx->cvdl->cuvidGetDecoderCaps, width, height, depth,
                                (int64_t)AVERROR(EINVAL), &result));
    return (int)(int64_t)result;
}
