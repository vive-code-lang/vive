/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_enhancement_streams.h>

typedef struct {
    DoviRpuContext *ctx;
    CodedBitstreamFragment *frag;
    CodedBitstreamUnit *nal;
    AV1RawMetadataITUTT35 *t35;
    const uint8_t *source;
    size_t source_size;
    AVDOVIMetadata *metadata;
    uint8_t *rpu;
    int size, error;
} DoviFragment;

static DoviFragment *dovi_job(uint64_t ref)
{
    return (void *)(uintptr_t)ref;
}

static AV1RawMetadata *dovi_av1_metadata(DoviFragment *job, uint64_t i)
{
    AV1RawOBU *obu = job->frag->units[i].content;
    return &obu->obu.metadata;
}

bool ff_vive_dovi_unit(uint64_t ref, uint64_t i, uint64_t *kind)
{
    *kind = dovi_job(ref)->frag->units[i].type;
    return true;
}

bool ff_vive_dovi_metadata_type(uint64_t ref, uint64_t i, uint64_t *kind)
{
    *kind = dovi_av1_metadata(dovi_job(ref), i)->metadata_type;
    return true;
}

bool ff_vive_dovi_t35(uint64_t ref, uint64_t i, uint64_t *country, uint64_t *size)
{
    DoviFragment *job = dovi_job(ref);
    job->t35 = &dovi_av1_metadata(job, i)->metadata.itut_t35;
    *country = job->t35->itu_t_t35_country_code;
    *size = job->t35->payload_size;
    return true;
}

bool ff_vive_dovi_provider(uint64_t ref, uint64_t i, uint64_t *provider, uint64_t *code)
{
    const uint8_t *src = dovi_job(ref)->t35->payload;
    *provider = AV_RB16(src);
    *code = AV_RB32(src + 2);
    return true;
}

bool ff_vive_dovi_delete(uint64_t ref, uint64_t i)
{
    ff_cbs_delete_unit(dovi_job(ref)->frag, i);
    return true;
}

bool ff_vive_dovi_hevc_source(uint64_t ref, uint64_t i, uint64_t *capacity, uint64_t *writable)
{
    DoviFragment *job = dovi_job(ref);
    job->nal = &job->frag->units[i];
    job->source = job->nal->data + 2;
    job->source_size = job->nal->data_size - 2;
    *capacity = job->nal->data_size;
    *writable = av_buffer_is_writable(job->nal->data_ref);
    return true;
}

bool ff_vive_dovi_av1_source(uint64_t ref, uint64_t i)
{
    DoviFragment *job = dovi_job(ref);
    job->source = job->t35->payload + 6;
    job->source_size = job->t35->payload_size - 6;
    return true;
}

bool ff_vive_dovi_parse(uint64_t ref)
{
    DoviFragment *job = dovi_job(ref);
    job->error = ff_dovi_rpu_parse(&job->ctx->dec, job->source, job->source_size, 0);
    return job->error >= 0;
}

bool ff_vive_dovi_metadata(uint64_t ref, uint64_t *present)
{
    DoviFragment *job = dovi_job(ref);
    job->error = ff_dovi_get_metadata(&job->ctx->dec, &job->metadata);
    *present = job->error > 0;
    return job->error >= 0;
}

bool ff_vive_dovi_reset_decoder(uint64_t ref)
{
    ff_dovi_ctx_flush(&dovi_job(ref)->ctx->dec);
    return true;
}

bool ff_vive_dovi_reset_encoder(uint64_t ref)
{
    ff_dovi_ctx_flush(&dovi_job(ref)->ctx->enc);
    return true;
}

bool ff_vive_dovi_generate(uint64_t ref, uint64_t flags)
{
    DoviFragment *job = dovi_job(ref);
    job->error = ff_dovi_rpu_generate(&job->ctx->enc, job->metadata, flags, &job->rpu, &job->size);
    av_freep(&job->metadata);
    return job->error >= 0;
}

bool ff_vive_dovi_length(uint64_t ref, uint64_t *size)
{
    *size = dovi_job(ref)->size;
    return true;
}

bool ff_vive_dovi_rewrite_hevc(uint64_t ref, uint64_t inplace)
{
    DoviFragment *job = dovi_job(ref);
    CodedBitstreamUnit *nal = job->nal;
    if (!inplace) {
        AVBufferRef *buffer = av_buffer_alloc(job->size + 3);
        if (!buffer) {
            job->error = AVERROR(ENOMEM);
            av_freep(&job->rpu);
            return false;
        }
        memcpy(buffer->data, nal->data, 3);
        av_buffer_unref(&nal->data_ref);
        nal->data = buffer->data;
        nal->data_ref = buffer;
        nal->data_bit_padding = 0;
    }
    if (job->size)
        memcpy(nal->data + 3, job->rpu, job->size);
    av_freep(&job->rpu);
    nal->data_size = job->size + 3;
    return true;
}

bool ff_vive_dovi_rewrite_av1(uint64_t ref)
{
    DoviFragment *job = dovi_job(ref);
    AVBufferRef *buffer = av_buffer_create(job->rpu, job->size, av_buffer_default_free, NULL, 0);
    if (!buffer) {
        job->error = AVERROR(ENOMEM);
        av_freep(&job->rpu);
        return false;
    }
    av_buffer_unref(&job->t35->payload_ref);
    job->t35->payload_ref = buffer;
    job->t35->payload = job->rpu + 1;
    job->t35->payload_size = job->size - 1;
    return true;
}

static int dovi_rpu_update_fragment_hevc(AVBSFContext *bsf, AVPacket *pkt, CodedBitstreamFragment *au)
{
    DoviFragment job = { .ctx = bsf->priv_data, .frag = au, .error = AVERROR_BUG };
    return vive_enh_dovi_hevc((uintptr_t)&job, au->nb_units, job.ctx->strip,
                             pkt && !(pkt->flags & AV_PKT_FLAG_KEY)) ? 0 : job.error;
}

static int dovi_rpu_update_fragment_av1(AVBSFContext *bsf, AVPacket *pkt, CodedBitstreamFragment *au)
{
    DoviFragment job = { .ctx = bsf->priv_data, .frag = au, .error = AVERROR_BUG };
    return vive_enh_dovi_av1((uintptr_t)&job, au->nb_units, job.ctx->strip,
                            pkt && !(pkt->flags & AV_PKT_FLAG_KEY)) ? 0 : job.error;
}

typedef struct {
    AVBSFContext *bsf;
    DoviRpuContext *ctx;
    AVDOVIDecoderConfigurationRecord *record;
    int error;
} DoviSetup;

bool ff_vive_dovi_remove_config(uint64_t ref)
{
    DoviSetup *job = (void *)(uintptr_t)ref;
    AVCodecParameters *par = job->bsf->par_out;
    av_packet_side_data_remove(par->coded_side_data, &par->nb_coded_side_data, AV_PKT_DATA_DOVI_CONF);
    return true;
}

bool ff_vive_dovi_load_config(uint64_t ref, uint64_t compression, uint64_t *present,
                              uint64_t *profile)
{
    DoviSetup *job = (void *)(uintptr_t)ref;
    AVCodecParameters *par = job->bsf->par_out;
    const AVPacketSideData *sd = av_packet_side_data_get(par->coded_side_data, par->nb_coded_side_data,
                                                         AV_PKT_DATA_DOVI_CONF);
    *present = !!sd;
    *profile = 0;
    if (sd) {
        job->record = (void *)sd->data;
        job->ctx->dec.cfg = *job->record;
        job->record->dv_md_compression = compression;
        *profile = job->record->dv_profile;
    }
    return true;
}

bool ff_vive_dovi_synthesize(uint64_t ref)
{
    DoviSetup *job = (void *)(uintptr_t)ref;
    DoviRpuContext *s = job->ctx;
    av_log(job->bsf, AV_LOG_WARNING, "No Dolby Vision configuration record found? Generating one, but results may be invalid.\n");
    job->error = ff_dovi_configure_from_codedpar(&s->enc, job->bsf->par_out, NULL, s->compression,
                                                 FF_COMPLIANCE_NORMAL);
    if (job->error < 0)
        return false;
    s->dec.cfg = s->enc.cfg;
    s->dec.cfg.dv_md_compression = AV_DOVI_COMPRESSION_EXTENDED;
    return true;
}

bool ff_vive_dovi_install_config(uint64_t ref)
{
    DoviSetup *job = (void *)(uintptr_t)ref;
    job->ctx->enc.cfg = *job->record;
    return true;
}

bool ff_vive_dovi_reject_config(uint64_t ref, uint64_t reason)
{
    DoviSetup *job = (void *)(uintptr_t)ref;
    int level = job->ctx->compression;
    if (!reason)
        av_log(job->bsf, AV_LOG_ERROR, "Invalid compression level: %d\n", level);
    else
        av_log(job->bsf, AV_LOG_ERROR, "Invalid compression level %d for Dolby Vision profile %d.\n",
               level, job->ctx->dec.cfg.dv_profile);
    job->error = AVERROR(EINVAL);
    return false;
}

static int dovi_prepare(AVBSFContext *bsf)
{
    DoviSetup job = { .bsf = bsf, .ctx = bsf->priv_data, .error = AVERROR_BUG };
    return vive_enh_dovi_config((uintptr_t)&job, job.ctx->compression, job.ctx->strip) ? 0 : job.error;
}
