/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Keep ephemeral PEM and fingerprint values in the caller's private scratch. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/tls.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static int save(const char *path, const void *data, size_t size)
{
    FILE *f = fopen(path, "wb");
    if (!f) return 0;
    int ok = fwrite(data, 1, size, f) == size;
    return fclose(f) == 0 && ok;
}

int main(int argc, char **argv)
{
    char key[MAX_CERTIFICATE_SIZE + 2], cert[MAX_CERTIFICATE_SIZE + 2], *fp = NULL;
    size_t nk = strtoul(argv[2], NULL, 10), nc = strtoul(argv[3], NULL, 10);
    char **fingerprint = atoi(argv[4]) ? &fp : NULL;
    int status;
    if (nk > MAX_CERTIFICATE_SIZE || nc > MAX_CERTIFICATE_SIZE) return 2;
    memset(key, 'X', sizeof(key));
    memset(cert, 'Y', sizeof(cert));
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "gen"))
        status = ff_ssl_gen_key_cert(key, nk, cert, nc, fingerprint);
    else
        status = ff_ssl_read_key_cert(argv[8], argv[9], key, nk, cert, nc, fingerprint);
    printf("status %d fingerprint %d\n", status, fp != NULL);
    if (key[nk] != 'X' || cert[nc] != 'Y') return 3;
    int ok = save(argv[5], key, nk) && save(argv[6], cert, nc) && save(argv[7], fp ? fp : "", fp ? strlen(fp) : 0);
    av_free(fp);
    return !ok;
}
