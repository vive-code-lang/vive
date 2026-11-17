/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVCodecContext *aac_startup_context(uint64_t job) { return (AVCodecContext *)(uintptr_t)job; }

bool AAC_BOOT(format)(uint64_t job)
{
    AVCodecContext *avctx = aac_startup_context(job);
    AACDecContext *ac = avctx->priv_data;
    ac->is_fixed = USE_FIXED;
    avctx->sample_fmt = USE_FIXED ? AV_SAMPLE_FMT_S32P : AV_SAMPLE_FMT_FLTP;
    return true;
}

bool AAC_BOOT(dsp)(uint64_t job)
{
    AACDecContext *ac = aac_startup_context(job)->priv_data;
    AAC_RENAME(aac_dsp_init)(&ac->dsp);
    return true;
}

bool AAC_BOOT(syntax)(uint64_t job)
{
    AACDecContext *ac = aac_startup_context(job)->priv_data;
    AAC_RENAME(aac_proc_init)(&ac->proc);
    return true;
}

bool AAC_BOOT(allocate)(uint64_t job)
{
    AVCodecContext *avctx = aac_startup_context(job);
    AACDecContext *ac = avctx->priv_data;
#if USE_FIXED
    ac->fdsp = avpriv_alloc_fixed_dsp(avctx->flags & AV_CODEC_FLAG_BITEXACT);
#else
    ac->fdsp = avpriv_float_dsp_alloc(avctx->flags & AV_CODEC_FLAG_BITEXACT);
#endif
    return ac->fdsp != NULL;
}

bool AAC_BOOT(once)(void)
{
    static AVOnce once = AV_ONCE_INIT;
#if USE_FIXED
    ff_thread_once(&once, init_tables_fixed_fn);
#else
    ff_thread_once(&once, init_tables_float_fn);
#endif
    return true;
}

bool AAC_BOOT(open)(uint64_t job, uint64_t *result)
{
    *result = (int64_t)ff_aac_decode_init(aac_startup_context(job));
    return true;
}
