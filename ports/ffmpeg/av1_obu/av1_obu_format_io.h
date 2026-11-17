/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct {
    const uint8_t *src;
    AVIOContext *pb, *metadata;
    AV1SequenceParameters *sequence;
    uint8_t *allocation, **result;
    int *size, *offset;
} ViveAV1Format;

bool ff_vive_a1c_emit(uint64_t job, uint64_t target, uint64_t start, uint64_t size, uint64_t at)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    if (target == 2)
        memcpy(j->allocation + at, j->src + start, size);
    else
        avio_write(target ? j->metadata : j->pb, j->src + start, size);
    return true;
}

bool ff_vive_a1c_borrowed(uint64_t job, uint64_t start, uint64_t size)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    *j->result = (uint8_t *)j->src;
    *j->offset = start;
    *j->size = size;
    return true;
}

bool ff_vive_a1c_buffer(uint64_t job, uint64_t size, uint64_t *allocated)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    j->allocation = av_malloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    *allocated = !!j->allocation;
    return true;
}

bool ff_vive_a1c_owned(uint64_t job, uint64_t size)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    memset(j->allocation + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    *j->result = j->allocation;
    *j->offset = 0;
    *j->size = size;
    j->allocation = NULL;
    return true;
}

bool ff_vive_a1c_fields(uint64_t job, uint64_t profile, uint64_t level, uint64_t tier, uint64_t depth,
                        uint64_t mono, uint64_t x, uint64_t y, uint64_t position, uint64_t description,
                        uint64_t primaries, uint64_t transfer, uint64_t matrix, uint64_t range)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    *j->sequence = (AV1SequenceParameters){
        .profile=profile, .level=level, .tier=tier, .bitdepth=depth, .monochrome=mono,
        .chroma_subsampling_x=x, .chroma_subsampling_y=y, .chroma_sample_position=position,
        .color_description_present_flag=description, .color_primaries=primaries,
        .transfer_characteristics=transfer, .matrix_coefficients=matrix, .color_range=range,
    };
    return true;
}

bool ff_vive_a1c_open_meta(uint64_t job, uint64_t *status)
{
    *status = avio_open_dyn_buf(&((ViveAV1Format *)(uintptr_t)job)->metadata);
    return true;
}

bool ff_vive_a1c_header(uint64_t job, uint64_t header)
{
    uint8_t bytes[4];
    AV_WB32(bytes, header);
    avio_write(((ViveAV1Format *)(uintptr_t)job)->pb, bytes, sizeof(bytes));
    return true;
}

bool ff_vive_a1c_write_meta(uint64_t job)
{
    ViveAV1Format *j = (ViveAV1Format *)(uintptr_t)job;
    uint8_t *metadata;
    int size = avio_get_dyn_buf(j->metadata, &metadata);
    if (size) avio_write(j->pb, metadata, size);
    return true;
}

int ff_av1_filter_obus(AVIOContext *pb, const uint8_t *buf, int size)
{
    ViveAV1Format j = {.src=buf, .pb=pb};
    uint64_t written;
    return vive_av1_format_filter((uintptr_t)&j, buf, FFMAX(size,0), !!pb, &written)
        ? (int)written : AVERROR_INVALIDDATA;
}

int ff_av1_filter_obus_buf(const uint8_t *src, uint8_t **out, int *size, int *offset)
{
    ViveAV1Format j = {.src=src, .result=out, .size=size, .offset=offset};
    uint64_t status;
    bool ok = vive_av1_format_buffer((uintptr_t)&j, src, FFMAX(*size,0), AVERROR(ENOMEM), &status);
    av_free(j.allocation);
    return ok ? (int)status : AVERROR_INVALIDDATA;
}

int ff_av1_parse_seq_header(AV1SequenceParameters *seq, const uint8_t *data, int size)
{
    ViveAV1Format j = {.src=data, .sequence=seq};
    uint64_t status;
    return vive_av1_format_sequence((uintptr_t)&j, data, FFMAX(size,0), INT_MAX-FFMAX(7, AV_INPUT_BUFFER_PADDING_SIZE*8),
                                    AVERROR_INVALIDDATA, AVERROR(ERANGE), &status) ? (int)status : AVERROR_INVALIDDATA;
}

int ff_isom_write_av1c(AVIOContext *pb, const uint8_t *data, int size, int write_seq_header)
{
    ViveAV1Format j = {.src=data, .pb=pb};
    uint64_t status;
    bool ok = vive_av1_format_record((uintptr_t)&j, data, FFMAX(size,0), write_seq_header,
                                     INT_MAX-FFMAX(7, AV_INPUT_BUFFER_PADDING_SIZE*8), AVERROR_INVALIDDATA, AVERROR(ERANGE),
                                     &status);
    ffio_free_dyn_buf(&j.metadata);
    return ok ? (int)status : AVERROR_INVALIDDATA;
}
