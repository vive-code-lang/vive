sphere_mux_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
sphere_mux_include := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"

sm-mov-probe.o: $(sphere_mux_probe) libavformat/movenc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_mux_include) -DSPHERE_MOV_PROBE -c "$(sphere_mux_probe)" -o $@
sm-mkv-probe.o: $(sphere_mux_probe) libavformat/matroskaenc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_mux_include) -DSPHERE_MKV_PROBE -c "$(sphere_mux_probe)" -o $@
sphere-mux-probe: $(sphere_mux_probe) sm-mov-probe.o sm-mkv-probe.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(sphere_mux_include) -c "$(sphere_mux_probe)" -o sm-probe-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) sm-probe-main.o sm-mov-probe.o sm-mkv-probe.o $(FF_EXTRALIBS))
