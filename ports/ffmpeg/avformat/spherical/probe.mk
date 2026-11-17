sphere_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
sphere_include := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"

sf-mov-probe.o: $(sphere_probe_source) libavformat/mov.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_include) -DSPHERE_MOV_PROBE -c "$(sphere_probe_source)" -o $@
sf-mkv-probe.o: $(sphere_probe_source) libavformat/matroskadec.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_include) -DSPHERE_MKV_PROBE -c "$(sphere_probe_source)" -o $@
sphere-format-probe: $(sphere_probe_source) sf-mov-probe.o sf-mkv-probe.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_include) -c "$(sphere_probe_source)" -o sf-probe-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) sf-probe-main.o sf-mov-probe.o sf-mkv-probe.o $(FF_EXTRALIBS))
