/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vse_write_bit(uint64_t coder, uint64_t model, uint64_t i, uint64_t bit)
{
    put_rac((RangeCoder *)(uintptr_t)coder, (uint8_t *)(uintptr_t)model + i, bit);
    return true;
}
static void put_symbol(RangeCoder *c, uint8_t *state, int value, int is_signed)
{
    vive_snow_write_code((uintptr_t)c, (uintptr_t)state, (int64_t)value, 1, is_signed);
}
static void put_symbol2(RangeCoder *c, uint8_t *state, int value, int exponent)
{
    vive_snow_write_code((uintptr_t)c, (uintptr_t)state, value, 2, (int64_t)exponent);
}
