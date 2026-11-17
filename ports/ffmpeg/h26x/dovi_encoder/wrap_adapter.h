/* SPDX-License-Identifier: LGPL-2.1-or-later */
DVE_LEAF(crc, uint64_t job, uint64_t size, uint64_t *crc)
{
    *crc = av_crc(av_crc_get_table(AV_CRC_32_IEEE), UINT32_MAX, dve_job(job)->s->rpu_buf, size);
    return true;
}

DVE_LEAF(output_buffer, uint64_t job, uint64_t capacity, uint64_t t35, uint64_t *present)
{
    ViveDOVIEncoder *j = dve_job(job);
    *j->out = av_malloc(capacity);
    *present = !!*j->out;
    if (*present && t35)
        init_put_bits(&j->bits, *j->out, capacity);
    return true;
}

DVE_LEAF(payload_bits, uint64_t job, uint64_t size)
{
    ViveDOVIEncoder *j = dve_job(job);
    ff_copy_bits(&j->bits, j->s->rpu_buf, size * 8);
    return true;
}

DVE_LEAF(payload_ebsp, uint64_t job, uint64_t size, uint64_t capacity, uint64_t *written)
{
    ViveDOVIEncoder *j = dve_job(job);
    return vive_dovi_encode_escape(j->s->rpu_buf, size, *j->out, capacity, written);
}

DVE_LEAF(size, uint64_t job, uint64_t length)
{
    *dve_job(job)->size = length;
    return true;
}

DVE_LEAF(move_raw, uint64_t job, uint64_t length)
{
    ViveDOVIEncoder *j = dve_job(job);
    *j->out = j->s->rpu_buf;
    *j->size = length;
    j->s->rpu_buf = NULL;
    j->s->rpu_buf_sz = 0;
    return true;
}
