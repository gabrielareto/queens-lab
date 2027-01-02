// Safeguarded Richardson. Arithmetic on the proposed step is dyadic.
// The remainder and transform estimates are checked BEFORE taking each step.
// The mixed predicate is checked on the actual dyadic update as well.
Trial directed(const Reading& initial,const Reading& b,const Gate& gate,int cap){
    const Q eps=gate.check.pad;
    const size_t dim=b.raw.size();
    vector<V> transform(n,V(n));
    for(int i=0;i<n;i++){
        Z x=2*grid[i]-S;
        transform[0][i]=S;transform[1][i]=x;
        for(int j=2;j<n;j++)
            transform[j][i]=((2*x*transform[j-1][i])>>B)-transform[j-2][i];
    }
    // Compute the inverse pointwise factor of the *frozen* profile.
    // Called at every correction, so retain that profile even after accepting
    // earlier outer updates.
    V inv(dim),d(dim);
    for(size_t h=0;h<dim;h++){
        const auto& row=gate.frozen.c[h/n]; Z v=row.back();
        for(int k=n-2;k>=0;k--)v=row[k]+((v*grid[h%n])>>B);
        Z den=S+initial.raw[h];
        if(2*den<S)throw Budget("diagonal too small for safeguarded division");
        inv[h]=fd(v*S,den);
        if(abs(inv[h])>17*S)throw Budget("pointwise scaling exceeds budget");
    }
    const Q stepLimit=gate.tau/4000000000UL;
    Q worst=0;
    Trial t;
    for(int i=1;i<=cap;i++){
        const Reading& r=i==1?b:t.b;
        Q a=radius(d);
        Q rem=768*a*(gate.drift+a/2);
        // epsilon bounds both raw samples and the signed Horner factors.
        // |inv - 1/D| <= 64 eps and |1/D| <= 18.
        Q werr=(64*eps*(r.hi+eps)+18*(eps+rem))/4+frac(1,S);
        V w(dim); Z wmax=0;
        for(size_t h=0;h<dim;h++){
            w[h]=fd(-r.raw[h]*inv[h],4*S);
            wmax=max(wmax,Z(abs(w[h])));
        }
        // True T_j at the root differs from table/S by at most 4 n^2/S.
        Q step=werr+n*(2*frac(wmax,S)*frac(4*n*n,S)+frac(1,S));
        worst=max(worst,step);
        if(step>stepLimit){ cerr<<"  directed_stop="<<i<<" bound="<<step.get_d()<<" limit="<<stepLimit.get_d()<<"\n";throw Budget("directed step exceeds perturbation budget"); }
        for(size_t h=0;h<dim;h+=n)for(int j=0;j<n;j++){
            Z sum=0;
            for(int u=0;u<n;u++)sum+=transform[j][u]*w[h+u];
            d[h+j]+=fd((j?2:1)*sum,n*S);
        }
        t=gate.test(d);
        if(t.defect<=gate.tau){
            cerr<<"  steps_checked="<<i<<" worst_perturbation="<<worst.get_d()
                <<" perturbation_limit="<<stepLimit.get_d()<<"\n";
            if(gate.pass(t,"directed",i))return t;
        }
    }
    throw Budget("directed Richardson exhausted");
}
