/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_spherical.h>
#include <spherical_catalog.h>

AVSphericalMapping *av_spherical_alloc(size_t *size)
{
    AVSphericalMapping *map = av_malloc(sizeof(*map));
    if (!map)
        return NULL;
    vive_spherical_defaults((uint8_t *)map, sizeof(*map), offsetof(AVSphericalMapping, projection), HAVE_BIGENDIAN);
    if (size)
        *size = sizeof(*map);
    return map;
}

void av_spherical_tile_bounds(const AVSphericalMapping *map, size_t width, size_t height,
                              size_t *left, size_t *top, size_t *right, size_t *bottom)
{
    uint64_t x, y, r, b;
    unsigned aliases = (left == top) | ((right == top) << 1);
    if (vive_spherical_tile(width, height, map->bound_left, map->bound_top, map->bound_right,
                            map->bound_bottom, aliases, SIZE_MAX, &x, &y, &r, &b)) {
        *left = x;
        *top = y;
        *right = r;
        *bottom = b;
    }
}

const char *av_spherical_projection_name(enum AVSphericalProjection projection)
{
    uint64_t offset;
    vive_spherical_name(spherical_projections, sizeof(spherical_projections), (unsigned)projection, &offset);
    return spherical_labels + offset;
}

int av_spherical_from_name(const char *name)
{
    uint64_t id;
    vive_spherical_from_name((const uint8_t *)name, av_strnlen(name, SPHERICAL_LONGEST_NAME),
                             (const uint8_t *)spherical_labels, sizeof(spherical_labels),
                             spherical_projections, sizeof(spherical_projections), &id);
    return (int)id;
}
