/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_arr_length(uint64_t data, uint64_t *size)
{
    *size = strlen(ARR_PTR(data));
    return true;
}
bool ff_vive_arr_octet(uint64_t data, uint64_t *byte)
{
    *byte = *(const uint8_t *)ARR_PTR(data);
    return true;
}
bool ff_vive_arr_put_octet(uint64_t data, uint64_t byte)
{
    *(uint8_t *)ARR_PTR(data) = byte;
    return true;
}
bool ff_vive_arr_set_elem(uint64_t object, uint64_t target, uint64_t option,
                          uint64_t text, uint64_t field, uint64_t *code)
{
    *code = (int64_t)opt_set_elem(ARR_PTR(object), ARR_PTR(target), ARR_PTR(option),
                                  ARR_PTR(text), ARR_PTR(field));
    return true;
}
bool ff_vive_arr_get_elem(uint64_t option, uint64_t field, uint64_t flags, uint64_t buf,
                          uint64_t *code, uint64_t *text, uint64_t *owns)
{
    uint8_t *part = ARR_PTR(buf);
    *code = (int64_t)opt_get_elem(ARR_PTR(option), &part, 128, ARR_PTR(field), flags);
    *text = (uintptr_t)part;
    *owns = part != ARR_PTR(buf);
    return true;
}
bool ff_vive_arr_report_count(uint64_t object, uint64_t option, uint64_t limit, uint64_t large)
{
    const AVOption *o = ARR_PTR(option);
    av_log(ARR_PTR(object), AV_LOG_ERROR, "Cannot assign %s than %u elements to array option %s\n",
           large ? "more" : "fewer", (unsigned)limit, o->name);
    return true;
}
