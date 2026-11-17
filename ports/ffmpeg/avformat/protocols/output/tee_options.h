/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocol_outputs.h>

typedef struct TeeOptionInput {
    void *log;
    char *source;
    AVDictionary **options;
    char *key, *value;
} TeeOptionInput;

bool ff_vive_tee_key_value(uint64_t ref, uint64_t offset, uint64_t *status, uint64_t *next)
{
    TeeOptionInput *input = (TeeOptionInput *)(uintptr_t)ref;
    const char *cursor = input->source + offset;
    *status = av_opt_get_key_value(&cursor, "=", ":]", 0, &input->key, &input->value);
    *next = cursor - input->source;
    return true;
}

bool ff_vive_tee_store_option(uint64_t ref, uint64_t *status)
{
    TeeOptionInput *input = (TeeOptionInput *)(uintptr_t)ref;
    *status = av_dict_set(input->options, input->key, input->value,
                          AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
    return true;
}

bool ff_vive_tee_bad_option(uint64_t ref, uint64_t offset)
{
    TeeOptionInput *input = (TeeOptionInput *)(uintptr_t)ref;
    av_log(input->log, AV_LOG_ERROR, "No option found near \"%s\"\n", input->source + offset);
    return true;
}

bool ff_vive_tee_clear_options(uint64_t ref)
{
    av_dict_free(((TeeOptionInput *)(uintptr_t)ref)->options);
    return true;
}

int ff_tee_parse_slave_options(void *log, char *slave, AVDictionary **options, char **filename)
{
    TeeOptionInput input = { log, slave, options };
    uint64_t status, offset;
    if (!vive_url_tee_options((uintptr_t)&input, (const uint8_t *)slave, strlen(slave),
                              AVERROR(EINVAL), &status, &offset)) return AVERROR_BUG;
    if (!status) *filename = slave + offset;
    return (int)status;
}
