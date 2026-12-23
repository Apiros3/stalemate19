import build
build.main()
objects=sorted(n+'.o' for n in build.expand(['TicketProbe']))
build.cmd(['leanc','-O3','-o','probe',*objects])
