/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool ff_vive_hmux_get_profile(uint64_t job, uint64_t *general_profile_space, uint64_t *general_tier_flag, uint64_t *general_profile_idc, uint64_t *general_profile_compatibility_flags, uint64_t *general_constraint_indicator_flags, uint64_t *general_level_idc)
{
    const HEVCDecoderConfigurationRecord *r = &hmux(job)->record;
    *general_profile_space = r->general_profile_space;
    *general_tier_flag = r->general_tier_flag;
    *general_profile_idc = r->general_profile_idc;
    *general_profile_compatibility_flags = r->general_profile_compatibility_flags;
    *general_constraint_indicator_flags = r->general_constraint_indicator_flags;
    *general_level_idc = r->general_level_idc;
    return true;
}

bool ff_vive_hmux_get_layout(uint64_t job, uint64_t *min_spatial_segmentation_idc, uint64_t *parallelismType, uint64_t *chromaFormat, uint64_t *bitDepthLumaMinus8, uint64_t *bitDepthChromaMinus8, uint64_t *numTemporalLayers, uint64_t *temporalIdNested, uint64_t *lengthSizeMinusOne)
{
    const HEVCDecoderConfigurationRecord *r = &hmux(job)->record;
    *min_spatial_segmentation_idc = r->min_spatial_segmentation_idc;
    *parallelismType = r->parallelismType;
    *chromaFormat = r->chromaFormat;
    *bitDepthLumaMinus8 = r->bitDepthLumaMinus8;
    *bitDepthChromaMinus8 = r->bitDepthChromaMinus8;
    *numTemporalLayers = r->numTemporalLayers;
    *temporalIdNested = r->temporalIdNested;
    *lengthSizeMinusOne = r->lengthSizeMinusOne;
    return true;
}

bool ff_vive_hmux_set_writer(uint64_t job, uint64_t configurationVersion, uint64_t min_spatial_segmentation_idc, uint64_t parallelismType, uint64_t avgFrameRate, uint64_t constantFrameRate)
{
    HEVCDecoderConfigurationRecord *r = &hmux(job)->record;
    r->configurationVersion = configurationVersion;
    r->min_spatial_segmentation_idc = min_spatial_segmentation_idc;
    r->parallelismType = parallelismType;
    r->avgFrameRate = avgFrameRate;
    r->constantFrameRate = constantFrameRate;
    return true;
}

bool ff_vive_hmux_group_size(uint64_t job, uint64_t group, uint64_t *size)
{
    *size = hmux(job)->record.arrays[group].numNalus;
    return true;
}

bool ff_vive_hmux_group_fields(uint64_t job, uint64_t group, uint64_t *complete, uint64_t *kind)
{
    const HVCCNALUnitArray *a = &hmux(job)->record.arrays[group];
    *complete = a->array_completeness;
    *kind = a->NAL_unit_type;
    return true;
}

bool ff_vive_hmux_unit_fields(uint64_t job, uint64_t group, uint64_t index, uint64_t *layer, uint64_t *size)
{
    const HVCCNALUnit *n = &hmux(job)->record.arrays[group].nal[index];
    *layer = n->nuh_layer_id;
    *size = n->nalUnitLength;
    return true;
}

bool ff_vive_hmux_save_count(uint64_t job, uint64_t group, uint64_t n)
{
    hmux(job)->included[group] = n;
    return true;
}

bool ff_vive_hmux_count(uint64_t job, uint64_t group, uint64_t *n)
{
    *n = hmux(job)->included[group];
    return true;
}

bool ff_vive_hmux_w8(uint64_t job, uint64_t value)
{
    avio_w8(hmux(job)->pb, value);
    return true;
}

bool ff_vive_hmux_w16(uint64_t job, uint64_t value)
{
    avio_wb16(hmux(job)->pb, value);
    return true;
}

bool ff_vive_hmux_w32(uint64_t job, uint64_t value)
{
    avio_wb32(hmux(job)->pb, value);
    return true;
}

bool ff_vive_hmux_payload(uint64_t job, uint64_t group, uint64_t index)
{
    const HVCCNALUnit *n = &hmux(job)->record.arrays[group].nal[index];
    avio_write(hmux(job)->pb, n->nalUnit, n->nalUnitLength);
    return true;
}

bool ff_vive_hmux_trace(uint64_t job, uint64_t is_lhvc, uint64_t groups)
{
    const HEVCDecoderConfigurationRecord *hvcc = &hmux(job)->record;
    void *logctx = hmux(job)->logctx;
    const uint8_t numOfArrays = groups;
    av_log(logctx, AV_LOG_TRACE,  "%s\n", is_lhvc ? "lhvC" : "hvcC");
    av_log(logctx, AV_LOG_TRACE,  "configurationVersion:              %"PRIu8"\n",
            hvcc->configurationVersion);
    if (!is_lhvc) {
        av_log(logctx, AV_LOG_TRACE,  "general_profile_space:             %"PRIu8"\n",
                hvcc->general_profile_space);
        av_log(logctx, AV_LOG_TRACE,  "general_tier_flag:                 %"PRIu8"\n",
                hvcc->general_tier_flag);
        av_log(logctx, AV_LOG_TRACE,  "general_profile_idc:               %"PRIu8"\n",
                hvcc->general_profile_idc);
        av_log(logctx, AV_LOG_TRACE, "general_profile_compatibility_flags: 0x%08"PRIx32"\n",
                hvcc->general_profile_compatibility_flags);
        av_log(logctx, AV_LOG_TRACE, "general_constraint_indicator_flags:  0x%012"PRIx64"\n",
                hvcc->general_constraint_indicator_flags);
        av_log(logctx, AV_LOG_TRACE,  "general_level_idc:                 %"PRIu8"\n",
                hvcc->general_level_idc);
    }
    av_log(logctx, AV_LOG_TRACE,  "min_spatial_segmentation_idc:      %"PRIu16"\n",
            hvcc->min_spatial_segmentation_idc);
    av_log(logctx, AV_LOG_TRACE,  "parallelismType:                   %"PRIu8"\n",
            hvcc->parallelismType);
    if (!is_lhvc) {
        av_log(logctx, AV_LOG_TRACE,  "chromaFormat:                      %"PRIu8"\n",
                hvcc->chromaFormat);
        av_log(logctx, AV_LOG_TRACE,  "bitDepthLumaMinus8:                %"PRIu8"\n",
                hvcc->bitDepthLumaMinus8);
        av_log(logctx, AV_LOG_TRACE,  "bitDepthChromaMinus8:              %"PRIu8"\n",
                hvcc->bitDepthChromaMinus8);
        av_log(logctx, AV_LOG_TRACE,  "avgFrameRate:                      %"PRIu16"\n",
                hvcc->avgFrameRate);
        av_log(logctx, AV_LOG_TRACE,  "constantFrameRate:                 %"PRIu8"\n",
                hvcc->constantFrameRate);
    }
    av_log(logctx, AV_LOG_TRACE,  "numTemporalLayers:                 %"PRIu8"\n",
            hvcc->numTemporalLayers);
    av_log(logctx, AV_LOG_TRACE,  "temporalIdNested:                  %"PRIu8"\n",
            hvcc->temporalIdNested);
    av_log(logctx, AV_LOG_TRACE,  "lengthSizeMinusOne:                %"PRIu8"\n",
            hvcc->lengthSizeMinusOne);
    av_log(logctx, AV_LOG_TRACE,  "numOfArrays:                       %"PRIu8"\n",
            numOfArrays);
    return true;
}

bool ff_vive_hmux_trace_group(uint64_t job, uint64_t group, uint64_t order, uint64_t count)
{
    const HVCCNALUnitArray *array = &hmux(job)->record.arrays[group];
    unsigned j = order;
    uint16_t n = count;
    void *logctx = hmux(job)->logctx;
    av_log(logctx, AV_LOG_TRACE, "array_completeness[%u]:             %"PRIu8"\n",
           j, array->array_completeness);
    av_log(logctx, AV_LOG_TRACE, "NAL_unit_type[%u]:                  %"PRIu8"\n",
           j, array->NAL_unit_type);
    av_log(logctx, AV_LOG_TRACE, "numNalus[%u]:                       %"PRIu16"\n",
           j, n);
    return true;
}

bool ff_vive_hmux_trace_unit(uint64_t job, uint64_t group, uint64_t order, uint64_t index)
{
    const HVCCNALUnitArray *array = &hmux(job)->record.arrays[group];
    unsigned j = order, k = index;
    void *logctx = hmux(job)->logctx;
    av_log(logctx, AV_LOG_TRACE,
            "nuh_layer_id[%u][%u]:                  %"PRIu8"\n",
           j, k, array->nal[k].nuh_layer_id);
    av_log(logctx, AV_LOG_TRACE,
            "nalUnitLength[%u][%u]:                 %"PRIu16"\n",
           j, k, array->nal[k].nalUnitLength);
    return true;
}
