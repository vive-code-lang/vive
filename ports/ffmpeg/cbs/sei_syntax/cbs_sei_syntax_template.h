/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef READ
#define CSEI_CURSOR .gb = rw
#define CSEI_WRITING 0
#else
#define CSEI_CURSOR .pb = rw
#define CSEI_WRITING 1
#endif

#define CSEI_PAYLOAD(name, type, call) \
    SEI_FUNC(name, (CodedBitstreamContext *ctx, RWContext *rw, type *record, SEIMessageState *state)) \
    { \
        CSEIJob job = { .ctx = ctx, CSEI_CURSOR, .record = record, .error = AVERROR_INVALIDDATA }; \
        uint64_t h = (uintptr_t)&job; \
        return call ? 0 : job.error; \
    }

CSEI_PAYLOAD(filler_payload, SEIRawFillerPayload, vive_csei_filler(h, CSEI_WRITING, CSEI_WRITING ? 0 : state->payload_size))
CSEI_PAYLOAD(user_data_registered, SEIRawUserDataRegistered, vive_csei_registered(h, CSEI_WRITING, CSEI_WRITING ? 0 : state->payload_size))
CSEI_PAYLOAD(user_data_unregistered, SEIRawUserDataUnregistered, vive_csei_unregistered(h, CSEI_WRITING, CSEI_WRITING ? 0 : state->payload_size))
CSEI_PAYLOAD(frame_packing_arrangement, SEIRawFramePackingArrangement, vive_csei_packing(h))
CSEI_PAYLOAD(decoded_picture_hash, SEIRawDecodedPictureHash, vive_csei_hash(h))
CSEI_PAYLOAD(mastering_display_colour_volume, SEIRawMasteringDisplayColourVolume, vive_csei_mastering(h))
CSEI_PAYLOAD(content_light_level_info, SEIRawContentLightLevelInfo, vive_csei_light(h))
CSEI_PAYLOAD(alternative_transfer_characteristics, SEIRawAlternativeTransferCharacteristics, vive_csei_transfer(h))
CSEI_PAYLOAD(ambient_viewing_environment, SEIRawAmbientViewingEnvironment, vive_csei_ambient(h))
CSEI_PAYLOAD(film_grain_characteristics, SEIRawFilmGrainCharacteristics, vive_csei_grain(h))
CSEI_PAYLOAD(display_orientation, SEIRawDisplayOrientation, vive_csei_orientation(h))
CSEI_PAYLOAD(frame_field_information, SEIRawFrameFieldInformation, vive_csei_frame_field(h))

int FUNC(message)(CodedBitstreamContext *ctx, RWContext *rw, SEIRawMessage *m)
{
    CSEIJob job = { .ctx = ctx, CSEI_CURSOR, .message = m, .error = AVERROR_INVALIDDATA };
    return vive_csei_message((uintptr_t)&job, CSEI_WRITING) ? 0 : job.error;
}
int FUNC(message_list)(CodedBitstreamContext *ctx, RWContext *rw, SEIRawMessageList *list, int prefix)
{
    CSEIJob job = { .ctx = ctx, CSEI_CURSOR, .list = list, .error = AVERROR_INVALIDDATA };
    return vive_csei_list((uintptr_t)&job, CSEI_WRITING) ? 0 : job.error;
}
#undef CSEI_PAYLOAD
#undef CSEI_WRITING
#undef CSEI_CURSOR
