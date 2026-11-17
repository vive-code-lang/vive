/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vm_empty_hex_width(uint64_t *length)
{
    int value, consumed = 0;
    *length = sscanf("0x", "%i%n", &value, &consumed) == 1 ? consumed : 0;
    return true;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    const MovieContext *m = ctx->priv;
    uint64_t status;
    uint8_t scratch[21];
    return vive_movie_command((uintptr_t)ctx, (const uint8_t *)cmd, strlen(cmd), (const uint8_t *)args, args ? strlen(args) : 0,
                              (uint8_t *)res, (res && res_len > 0) ? (size_t)res_len : 0,
                              scratch, sizeof(scratch), ctx->nb_outputs, m->format_ctx->duration,
                              AVERROR(EINVAL), AVERROR(ENOSYS), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
