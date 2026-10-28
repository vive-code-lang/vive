// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _GNU_SOURCE
#include "registry.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_natural_schema_version_order(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

static char *path_join(const char *base, const char *leaf) {
    size_t n = strlen(base) + strlen(leaf) + 2;
    char *path = malloc(n);
    if (path) snprintf(path, n, "%s/%s", base, leaf);
    return path;
}

static struct collection *new_collection(const char *directory) {
    struct collection *entry = calloc(1, sizeof(*entry));
    if (entry) {
        entry->store = path_join(directory, "documents.store");
        if (!entry->store) { free(entry); return NULL; }
    }
    return entry;
}

static void free_collection(struct collection *entry) {
    if (entry) { free(entry->store); free(entry); }
}

static bool insert(struct registry *registry, struct collection *entry) {
    struct collection **at = &registry->first;
    while (*at) {
        const struct schema *prior = &(*at)->schema;
        uint64_t order;
        if (prior->version_prefix != entry->schema.version_prefix) {
            order = prior->version_prefix < entry->schema.version_prefix ? 0 : 2;
        } else if (!vive_natural_schema_version_order(prior->bind, prior->bind_size,
                entry->schema.bind, entry->schema.bind_size, &order)) {
            return false;
        }
        if (order != 0) break;
        at = &(*at)->next;
    }
    entry->next = *at;
    *at = entry;
    return true;
}

struct collection *registry_find(struct registry *registry, const uint8_t *name, size_t length) {
    for (struct collection *entry = registry->first; entry; entry = entry->next)
        if (entry->schema.name_size == length && !memcmp(entry->schema.name, name, length))
            return entry;
    return NULL;
}

static bool load_collection(struct registry *registry, const char *name, const char *client,
                            registry_check_store check_store) {
    struct stat subdir;
    if (fstatat(registry->fd, name, &subdir, AT_SYMLINK_NOFOLLOW) < 0 || !S_ISDIR(subdir.st_mode))
        return false;
    char *dir = path_join(registry->path, name);
    if (!dir) return false;
    char *sdl = path_join(dir, "schema.graphql");
    struct collection *entry = new_collection(dir);
    struct stat st;
    bool ok = sdl && entry && rest_read_schema(sdl, &entry->schema) &&
              !strcmp(name, (const char *)entry->schema.name) &&
              lstat(entry->store, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0 &&
              check_store(client, entry->store, &entry->schema, false);
    if (ok) {
        uint8_t work[NATURAL_COLLECTION_METADATA_WORK];
        uint64_t status;
        ok = vive_natural_collection_metadata(entry->schema.sdl, entry->schema.sdl_size,
            NULL, 0, 0, entry->metadata, sizeof(entry->metadata), work, sizeof(work),
            &status, &entry->metadata_size) && status == 200;
    }
    if (ok) ok = insert(registry, entry);
    if (!ok) free_collection(entry);
    free(sdl);
    free(dir);
    return ok;
}

void registry_close(struct registry *registry) {
    while (registry->first) {
        struct collection *entry = registry->first;
        registry->first = entry->next;
        free_collection(entry);
    }
    if (registry->fd >= 0) close(registry->fd);
    registry->fd = -1;
}

bool registry_open(struct registry *registry, const char *path, const char *client,
                   registry_check_store check_store) {
    registry->path = path;
    registry->fd = open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (registry->fd < 0) return false;
    if (flock(registry->fd, LOCK_EX | LOCK_NB) < 0) goto fail;
    int scan = fcntl(registry->fd, F_DUPFD_CLOEXEC, 0);
    if (scan < 0) goto fail;
    DIR *dir = fdopendir(scan);
    if (!dir) { close(scan); goto fail; }
    bool ok = true;
    for (;;) {
        errno = 0;
        struct dirent *item = readdir(dir);
        if (!item) { ok = errno == 0; break; }
        if (item->d_name[0] == '.') continue;
        if (!load_collection(registry, item->d_name, client, check_store)) { ok = false; break; }
    }
    if (closedir(dir)) ok = false;
    if (ok) return true;
fail:
    registry_close(registry);
    return false;
}

static bool write_schema(const char *path, const struct schema *schema) {
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd < 0) return false;
    FILE *file = fdopen(fd, "wb");
    if (!file) { close(fd); return false; }
    bool ok = fwrite(schema->sdl, 1, schema->sdl_size, file) == schema->sdl_size &&
              fflush(file) == 0 && fsync(fd) == 0;
    return fclose(file) == 0 && ok;
}

bool registry_create(struct registry *registry, const struct schema *schema, const char *client,
                     registry_check_store check_store, const uint8_t *metadata, size_t metadata_size) {
    char *destination = path_join(registry->path, (const char *)schema->name);
    char *stage = path_join(registry->path, ".new-XXXXXX");
    struct collection *entry = destination ? new_collection(destination) : NULL;
    char *sdl = NULL, *store = NULL;
    int dir = -1;
    bool staged = false, published = false, ok = false;
    if (!entry || !stage || !mkdtemp(stage)) goto done;
    staged = true;
    sdl = path_join(stage, "schema.graphql");
    store = path_join(stage, "documents.store");
    dir = open(stage, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (!sdl || !store || dir < 0 || !write_schema(sdl, schema) ||
        !check_store(client, store, schema, true) || fsync(dir) < 0 ||
        renameat2(AT_FDCWD, stage, AT_FDCWD, destination, RENAME_NOREPLACE) < 0) goto done;
    published = true;
    if (fsync(registry->fd) < 0) goto done;
    entry->schema = *schema;
    memcpy(entry->metadata, metadata, metadata_size);
    entry->metadata_size = metadata_size;
    if (!insert(registry, entry)) goto done;
    entry = NULL;
    ok = true;
done:
    if (dir >= 0) close(dir);
    if (staged && !published) {
        if (store) unlink(store);
        if (sdl) unlink(sdl);
        rmdir(stage);
    }
    free_collection(entry);
    free(sdl);
    free(store);
    free(stage);
    free(destination);
    return ok;
}
