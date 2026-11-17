grain_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))reconstruction_probe.c
GRAIN_REF ?= ../src-stock/libavcodec/aom_film_grain.c
grain_reference_names = -Dff_aom_apply_film_grain=ff_reference_aom_apply \
                        -Dff_aom_parse_film_grain_sets=ff_reference_aom_parse \
                        -Dff_aom_attach_film_grain_sets=ff_reference_aom_attach \
                        -Dff_aom_uninit_film_grain_params=ff_reference_aom_uninit

aom-grain-reconstruction: $(grain_probe_source) $(GRAIN_REF) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(grain_probe_source)" -o grain-reconstruction.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" $(grain_reference_names) -c "$(GRAIN_REF)" -o grain-reference.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) grain-reconstruction.o grain-reference.o $(FF_EXTRALIBS))
