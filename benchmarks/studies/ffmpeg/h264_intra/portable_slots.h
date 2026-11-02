/* Keep architecture dispatch everywhere except the slots installed by the checked port. */
static void use_portable_slots(H264PredContext *selected, const H264PredContext *stock,
                               const H264PredContext *portable)
{
#define RESTORE(table)                                                               \
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(selected->table); ++i)                   \
        if (selected->table[i] != stock->table[i])                                   \
            selected->table[i] = portable->table[i];
    RESTORE(pred16x16)
    RESTORE(pred4x4)
    RESTORE(pred8x8)
    RESTORE(pred8x8l)
    RESTORE(pred4x4_add)
    RESTORE(pred8x8l_add)
    RESTORE(pred8x8l_filter_add)
    RESTORE(pred8x8_add)
    RESTORE(pred16x16_add)
#undef RESTORE
}
