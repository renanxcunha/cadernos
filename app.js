window.API_CADERNOS='https://script.google.com/macros/s/AKfycbwDWIchczpUlDdHwCVAVdfFFB1MRC6C_09XTx0fdEZwQU2yyCEMftsWPgxGkqLFPxHW/exec';window.LOGIN_CADERNOS='https://script.google.com/macros/s/AKfycbxzYGT-wO7EXStbIY6aEB3KSlAzD-s6CuIWVhNEopVabe_Zk_BIRe_2bfJvlpjpIAMe/exec#atalho';
// Correção de documento fotografado: acha a folha, endireita, tira sombra. Roda no próprio aparelho.
const Scan=(()=>{
const mk=(w,h)=>{const c=document.createElement('canvas');c.width=Math.round(w);c.height=Math.round(h);return c};
const ctx=c=>c.getContext('2d',{willReadFrequently:true});
function shrink(src,max){const w=src.naturalWidth||src.width,h=src.naturalHeight||src.height,k=Math.min(1,max/Math.max(w,h)),c=mk(w*k,h*k),x=ctx(c);x.imageSmoothingQuality='high';x.drawImage(src,0,0,c.width,c.height);return c}
function blur(a,w,h,r){const t=new Float32Array(a.length),o=new Float32Array(a.length);
 const pass=(s,d,n,m,st,ln)=>{for(let j=0;j<m;j++){let z=0;const b=j*ln;for(let i=-r;i<=r;i++)z+=s[b+Math.min(n-1,Math.max(0,i))*st];for(let i=0;i<n;i++){d[b+i*st]=z/(2*r+1);z+=s[b+Math.min(n-1,i+r+1)*st]-s[b+Math.max(0,i-r)*st]}}};
 pass(a,t,w,h,1,w);pass(t,o,h,w,w,1);return o}
function solve(A,b){const n=b.length;for(let i=0;i<n;i++){let p=i;for(let r=i+1;r<n;r++)if(Math.abs(A[r][i])>Math.abs(A[p][i]))p=r;[A[i],A[p]]=[A[p],A[i]];[b[i],b[p]]=[b[p],b[i]];for(let r=i+1;r<n;r++){const f=A[r][i]/A[i][i];for(let c=i;c<n;c++)A[r][c]-=f*A[i][c];b[r]-=f*b[i]}}
 const x=Array(n);for(let i=n-1;i>=0;i--){let s=b[i];for(let c=i+1;c<n;c++)s-=A[i][c]*x[c];x[i]=s/A[i][i]}return x}
// transformação que leva os 4 pontos "de" aos 4 pontos "para"
function homography(from,to){const A=[],b=[];from.forEach(([x,y],i)=>{const[u,v]=to[i];A.push([x,y,1,0,0,0,-u*x,-u*y]);b.push(u);A.push([0,0,0,x,y,1,-v*x,-v*y]);b.push(v)});return[...solve(A,b),1]}
const dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
const area=q=>Math.abs(q.reduce((s,p,i)=>{const n=q[(i+1)%q.length];return s+p[0]*n[1]-n[0]*p[1]},0))/2;
function hull(P){P.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const cr=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]);const half=L=>{const s=[];for(const p of L){while(s.length>1&&cr(s[s.length-2],s[s.length-1],p)<=0)s.pop();s.push(p)}s.pop();return s};return[...half(P),...half([...P].reverse())]}
function order(q){const cx=q.reduce((s,p)=>s+p[0],0)/4,cy=q.reduce((s,p)=>s+p[1],0)/4;q=[...q].sort((a,b)=>Math.atan2(a[1]-cy,a[0]-cx)-Math.atan2(b[1]-cy,b[0]-cx));let k=0;q.forEach((p,i)=>{if(p[0]+p[1]<q[k][0]+q[k][1])k=i});return[0,1,2,3].map(i=>q[(k+i)%4])}
const inset=q=>{const x=q.reduce((s,p)=>s+p[0],0)/4,y=q.reduce((s,p)=>s+p[1],0)/4;return q.map(p=>[p[0]+(x-p[0])*.016,p[1]+(y-p[1])*.016])};
// acha a folha pelas bordas: procura as retas da foto e escolhe as 4 que melhor fecham uma folha. Cantos em 0..1
function detect(src){
 const c=shrink(src,360),w=c.width,h=c.height,d=ctx(c).getImageData(0,0,w,h).data,N=w*h,G=new Float32Array(N),A=new Float32Array(N);
 // borda mais forte entre brilho e cor; o log compara proporções, então a sombra pesa menos
 const ch=[0,1,2].map(e=>{const g=new Float32Array(N);for(let i=0;i<N;i++)g[i]=Math.log(d[i*4+e]+12)*60;return blur(g,w,h,1)});
 const lum=new Float32Array(N);for(let i=0;i<N;i++)lum[i]=(ch[0][i]+ch[1][i]+ch[2][i])/3;
 for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x;let m=0,an=0;for(const g of ch){const gx=g[i+1]-g[i-1]+.5*(g[i+1+w]-g[i-1+w]+g[i+1-w]-g[i-1-w]),gy=g[i+w]-g[i-w]+.5*(g[i+w+1]-g[i-w+1]+g[i+w-1]-g[i-w-1]),z=Math.hypot(gx,gy);if(z>m){m=z;an=Math.atan2(gy,gx)}}G[i]=m;A[i]=an}
 const E=new Float32Array(N);for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x,m=G[i];if(m<3)continue;const ux=Math.round(Math.cos(A[i])),uy=Math.round(Math.sin(A[i]));if(m>=G[i+ux+uy*w]&&m>=G[i-ux-uy*w])E[i]=Math.min(1,m/14)}
 // Hough com sentido: guarda de que lado está o claro
 const T=360,R=Math.ceil(Math.hypot(w,h)),H=new Float32Array(T*(2*R+1)),st=Math.PI*2/T;
 for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){const i=y*w+x;if(!E[i])continue;const t0=Math.round(A[i]/st);for(let k=-3;k<=3;k++){const t=((t0+k)%T+T)%T,r=Math.round(x*Math.cos(t*st)+y*Math.sin(t*st))+R;H[t*(2*R+1)+r]+=E[i]*(1-Math.abs(k)*.15)}}
 const lines=[],W2=2*R+1;for(let n=0;n<26;n++){let b=0,bi=0;for(let i=0;i<H.length;i++)if(H[i]>b){b=H[i];bi=i}if(b<Math.min(w,h)*.1)break;const t=bi/W2|0,r=bi%W2;lines.push({t:t*st,r:r-R,b});for(let k=-7;k<=7;k++){const q=((t+k)%T+T)%T;for(let j=-7;j<=7;j++)if(r+j>=0&&r+j<W2)H[q*W2+r+j]=0}}
 const cross=(a,b)=>{const z=Math.cos(a.t)*Math.sin(b.t)-Math.sin(a.t)*Math.cos(b.t);if(Math.abs(z)<.35)return null;return[(a.r*Math.sin(b.t)-b.r*Math.sin(a.t))/z,(Math.cos(a.t)*b.r-Math.cos(b.t)*a.r)/z]};
 // quanto do lado tem borda de verdade, com o claro para dentro
 const side=(p,q,cx,cy)=>{const L=dist(p,q),n=Math.max(8,L/2|0);let nx=(q[1]-p[1])/L,ny=-(q[0]-p[0])/L;if((cx-p[0])*nx+(cy-p[1])*ny<0){nx=-nx;ny=-ny}let s=0,o=0,f=0;for(let k=0;k<n;k++){const x=p[0]+(q[0]-p[0])*(k+.5)/n,y=p[1]+(q[1]-p[1])*(k+.5)/n;let best=0;for(let j=-2;j<=2;j++){const X=Math.round(x+nx*j),Y=Math.round(y+ny*j);if(X<2||Y<2||X>w-3||Y>h-3){if(!j)f++;continue}const i=Y*w+X;if(E[i]){const co=Math.cos(A[i])*nx+Math.sin(A[i])*ny;if(co>.85)best=Math.max(best,.55+.45*E[i]);else if(co<-.85)best=Math.max(best,.25)}}s+=best}return{v:s/n,f:f/n}};
 let top=null,second=0;const V=lines;
 const ang=(a,b)=>{let z=Math.abs(a.t-b.t)%(2*Math.PI);return z>Math.PI?2*Math.PI-z:z};
 for(let a=0;a<V.length;a++)for(let b=a+1;b<V.length;b++){if(ang(V[a],V[b])<2.5)continue;for(let e=0;e<V.length;e++)for(let f=e+1;f<V.length;f++){if(e==a||e==b||f==a||f==b||ang(V[e],V[f])<2.5)continue;if(a>e)continue;
  const P=[cross(V[a],V[e]),cross(V[e],V[b]),cross(V[b],V[f]),cross(V[f],V[a])];if(P.some(p=>!p||p[0]<-w*.04||p[1]<-h*.04||p[0]>w*1.04||p[1]>h*1.04))continue;
  const ar=area(P);if(ar<N*.08)continue;let ok=1;for(let i=0;i<4;i++){const u=P[(i+3)%4],v=P[i],z=P[(i+1)%4],co=((u[0]-v[0])*(z[0]-v[0])+(u[1]-v[1])*(z[1]-v[1]))/(dist(u,v)*dist(z,v));if(Math.abs(co)>.62)ok=0}if(!ok)continue;
  const cx=(P[0][0]+P[1][0]+P[2][0]+P[3][0])/4,cy=(P[0][1]+P[1][1]+P[2][1]+P[3][1])/4,S=P.map((p,i)=>side(p,P[(i+1)%4],cx,cy)),mn=Math.min(...S.map(x=>x.v)),av=S.reduce((s,x)=>s+x.v,0)/4;
  const score=(av*.6+mn*.4)*(.78+.22*Math.min(1,ar/(N*.45)));if(!top||score>top.s)top={s:score,mn,q:P}}}
 if(!top||top.s<.42||top.mn<.22)return{ok:false,s:top&&top.s,q:[[.06,.06],[.94,.06],[.94,.94],[.06,.94]]};
 const k=v=>Math.min(1,Math.max(0,v));return{ok:true,s:top.s,q:inset(order(top.q).map(([x,y])=>[k((x+.5)/w),k((y+.5)/h)]))};
}
function warp(src,q,max=1900){
 const s=shrink(src,2600),w=s.width,h=s.height,P=q.map(([x,y])=>[x*w,y*h]);
 let W=(dist(P[0],P[1])+dist(P[3],P[2]))/2,Hh=(dist(P[0],P[3])+dist(P[1],P[2]))/2;
 const r=Math.max(W,Hh)/Math.min(W,Hh);if(r>1.2&&r<1.53){if(Hh>W)Hh=W*1.414;else W=Hh*1.414}
 const k=Math.min(1.5,max/Math.max(W,Hh));W=Math.round(W*k);Hh=Math.round(Hh*k);
 const M=homography([[0,0],[W,0],[W,Hh],[0,Hh]],P),S=ctx(s).getImageData(0,0,w,h).data,o=mk(W,Hh),x=ctx(o),I=x.createImageData(W,Hh),D=I.data;
 for(let j=0,t=0;j<Hh;j++)for(let i=0;i<W;i++,t+=4){const z=M[6]*i+M[7]*j+1,u=Math.min(w-1.01,Math.max(0,(M[0]*i+M[1]*j+M[2])/z)),v=Math.min(h-1.01,Math.max(0,(M[3]*i+M[4]*j+M[5])/z)),a=u|0,b=v|0,fx=u-a,fy=v-b,p=(b*w+a)*4;
  for(let e=0;e<3;e++)D[t+e]=(S[p+e]*(1-fx)+S[p+4+e]*fx)*(1-fy)+(S[p+w*4+e]*(1-fx)+S[p+w*4+4+e]*fx)*fy;D[t+3]=255}
 x.putImageData(I,0,0);return o}
// sobra de mesa na beirada: pinta com a cor do papel vizinho. Só mexe em faixa rasa ligada à borda; o que entra mais fundo é conteúdo e fica
function mesa(d,w,h){
 const b=Math.max(4,Math.round(Math.max(w,h)/190)),W=Math.ceil(w/b),H=Math.ceil(h/b),g=new Float32Array(W*H*3);
 for(let Y=0;Y<H;Y++)for(let X=0;X<W;X++){const v=[];for(let y=Y*b;y<Math.min(h,Y*b+b);y+=2)for(let x=X*b;x<Math.min(w,X*b+b);x+=2){const t=(y*w+x)*4;v.push([d[t],d[t+1],d[t+2]])}v.sort((p,q)=>p[0]+p[1]+p[2]-q[0]-q[1]-q[2]);const m=v[v.length*.7|0];for(let e=0;e<3;e++)g[(Y*W+X)*3+e]=m[e]}
 const mx=Math.ceil(W*.09),my=Math.ceil(H*.09),ref=(X,Y)=>{const x=Math.min(W-mx-2,Math.max(mx+1,X)),y=Math.min(H-my-2,Math.max(my+1,Y)),v=[];for(let j=-2;j<=2;j++)for(let i=-2;i<=2;i++){const k=(Math.min(H-1,Math.max(0,y+j))*W+Math.min(W-1,Math.max(0,x+i)))*3;v.push([g[k],g[k+1],g[k+2]])}v.sort((p,q)=>p[0]+p[1]+p[2]-q[0]-q[1]-q[2]);return v[18]};
 const F=new Uint8Array(W*H);for(let Y=0;Y<H;Y++)for(let X=0;X<W;X++){if(X>=mx&&X<W-mx&&Y>=my&&Y<H-my)continue;const k=(Y*W+X)*3,r=ref(X,Y),s=g[k]+g[k+1]+g[k+2]+1,z=r[0]+r[1]+r[2]+1;let c=0;for(let e=0;e<3;e++)c+=Math.abs(g[k+e]/s-r[e]/z);if(s<z*.62||c>.075&&s<z*1.02)F[Y*W+X]=1}
 const V=new Uint8Array(W*H);for(let i=0;i<W*H;i++){const X=i%W,Y=i/W|0;if(!F[i]||V[i]||X&&Y&&X<W-1&&Y<H-1)continue;const q=[i],c=[];V[i]=1;let deep=0;while(q.length){const n=q.pop(),x=n%W,y=n/W|0;c.push(n);if(Math.min(x/W,1-(x+1)/W,y/H,1-(y+1)/H)>.055)deep=1;for(const[u,v]of[[1,0],[-1,0],[0,1],[0,-1]]){const a=x+u,e=y+v;if(a>=0&&e>=0&&a<W&&e<H&&F[e*W+a]&&!V[e*W+a]){V[e*W+a]=1;q.push(e*W+a)}}}
  if(deep)continue;const S=new Set(c);for(const n of c)for(let j=-1;j<2;j++)for(let i=-1;i<2;i++){const a=n%W+i,e=(n/W|0)+j;if(a>=0&&e>=0&&a<W&&e<H)S.add(e*W+a)}
  for(const n of S){const X=n%W,Y=n/W|0;let x0=X,y0=Y;for(let u=0;u<W+H&&(S.has(y0*W+x0)||F[y0*W+x0]);u++){const dx=W/2-x0,dy=H/2-y0;if(Math.abs(dx)*H>Math.abs(dy)*W)x0+=Math.sign(dx);else y0+=Math.sign(dy)||1}const k0=(y0*W+x0)*3,r=[g[k0],g[k0+1],g[k0+2]];for(let y=Y*b;y<Math.min(h,Y*b+b);y++)for(let x=X*b;x<Math.min(w,X*b+b);x++){const t=(y*w+x)*4;d[t]=r[0];d[t+1]=r[1];d[t+2]=r[2]}}}}
// fios e sombras da beira do papel, já com o fundo branco
function borda(d,w,h){const lim=Math.round(Math.max(w,h)*.03),V=new Uint8Array(w*h),ink=i=>Math.min(d[i*4],d[i*4+1],d[i*4+2])<236;
 const seed=i=>{if(V[i]||!ink(i))return;const q=[i],c=[];V[i]=1;let deep=0;while(q.length){const n=q.pop(),x=n%w,y=n/w|0;c.push(n);if(Math.min(x,w-1-x,y,h-1-y)>lim)deep=1;for(let j=-1;j<2;j++)for(let k=-1;k<2;k++){const a=x+k,e=y+j;if(a>=0&&e>=0&&a<w&&e<h){const p=e*w+a;if(!V[p]&&ink(p)){V[p]=1;q.push(p)}}}}
  if(deep)return;for(const n of c){const x=n%w,y=n/w|0;for(let j=-2;j<3;j++)for(let k=-2;k<3;k++){const a=x+k,e=y+j;if(a>=0&&e>=0&&a<w&&e<h){const t=(e*w+a)*4;d[t]=d[t+1]=d[t+2]=255}}}};
 const m=Math.round(Math.max(w,h)*.004);for(let r=0;r<=m;r++){for(let x=0;x<w;x++){seed(r*w+x);seed((h-1-r)*w+x)}for(let y=0;y<h;y++){seed(y*w+r);seed(y*w+w-1-r)}}}
// deixa as linhas de texto na horizontal: procura a inclinação em que as linhas ficam mais separadas
function giro(o){const s=shrink(o,900),w=s.width,h=s.height,d=ctx(s).getImageData(0,0,w,h).data,P=[];for(let y=h*.05|0;y<h*.95;y++)for(let x=w*.07|0;x<w*.93;x++){const t=(y*w+x)*4;if(d[t]*.3+d[t+1]*.59+d[t+2]*.11<150)P.push(x-w/2,y)}
 if(P.length<1200)return 0;const f=a=>{const k=Math.tan(a*Math.PI/180),H=new Float32Array(h+200);for(let i=0;i<P.length;i+=2)H[Math.round(P[i+1]+P[i]*k)+100]++;let z=0;for(let i=1;i<H.length;i++)z+=(H[i]-H[i-1])**2;return z};
 const z=f(0);let b=0,v=z;for(let a=-7;a<=7;a+=.25){const n=f(a);if(n>v){v=n;b=a}}const c=b;if(c)for(let a=c-.25;a<=c+.25;a+=.05){const n=f(a);if(n>v){v=n;b=a}}return v>z*1.12&&Math.abs(b)<6.8?b:0}
function nivel(o){const a=giro(o);if(!a)return o;const k=Math.tan(a*Math.PI/180),n=mk(o.width,o.height),x=ctx(n);x.fillStyle='#fff';x.fillRect(0,0,n.width,n.height);x.imageSmoothingQuality='high';x.setTransform(1,k,0,1,0,-k*o.width/2);x.drawImage(o,0,0);return n}
// divide cada cor pela luz do papel ao redor: some a sombra, ficam tinta e carimbo
function clean(src,mode='cor'){
 const w=src.width,h=src.height,o=mk(w,h),x=ctx(o),I=ctx(src).getImageData(0,0,w,h),d=I.data;if(mode=='original'){x.putImageData(I,0,0);return o}
 mesa(d,w,h);const b=Math.max(8,Math.round(Math.max(w,h)/90)),gw=Math.ceil(w/b),gh=Math.ceil(h/b),bg=[];
 for(let e=0;e<3;e++){let g=new Float32Array(gw*gh);for(let Y=0;Y<gh;Y++)for(let X=0;X<gw;X++){const v=[];for(let y=Y*b;y<Math.min(h,Y*b+b);y+=2)for(let z=X*b;z<Math.min(w,X*b+b);z+=2)v.push(d[(y*w+z)*4+e]);v.sort((p,q)=>p-q);g[Y*gw+X]=v[v.length*.85|0]}
  let m=new Float32Array(g);for(let n=0;n<2;n++){const t=new Float32Array(m);for(let Y=0;Y<gh;Y++)for(let X=0;X<gw;X++){let z=0;for(let j=-1;j<2;j++)for(let i=-1;i<2;i++)z=Math.max(z,t[Math.min(gh-1,Math.max(0,Y+j))*gw+Math.min(gw-1,Math.max(0,X+i))]);m[Y*gw+X]=z}}
  bg.push(blur(m,gw,gh,2))}
 for(let y=0,t=0;y<h;y++){const v=Math.min(gh-1.001,Math.max(0,(y+.5)/b-.5)),Y=v|0,fy=v-Y,Y1=Math.min(gh-1,Y+1);for(let z=0;z<w;z++,t+=4){const u=Math.min(gw-1.001,Math.max(0,(z+.5)/b-.5)),X=u|0,fx=u-X,X1=Math.min(gw-1,X+1);
  for(let e=0;e<3;e++){const g=bg[e],l=(g[Y*gw+X]*(1-fx)+g[Y*gw+X1]*fx)*(1-fy)+(g[Y1*gw+X]*(1-fx)+g[Y1*gw+X1]*fx)*fy;let r=d[t+e]/Math.max(30,l);r=Math.min(1,Math.max(0,(r-.22)/.61));d[t+e]=255*r**1.15}
  if(mode=='pb'){const l=d[t]*.3+d[t+1]*.59+d[t+2]*.11;d[t]=d[t+1]=d[t+2]=Math.min(255,Math.max(0,(l-70)*1.7))}}}
 borda(d,w,h);x.putImageData(I,0,0);return nivel(o)}
function turn(src,n){n=(n%4+4)%4;if(!n)return src;const o=n%2?mk(src.height,src.width):mk(src.width,src.height),x=ctx(o);x.translate(o.width/2,o.height/2);x.rotate(n*Math.PI/2);x.drawImage(src,-src.width/2,-src.height/2);return o}
// foto de exemplo: folha torta, em mesa de madeira, com sombra
function example(Q=[[260,170],[985,255],[1060,1290],[120,1215]],tom=['#8a5a36','#5f3b22']){
 const W=700,H=990,p=mk(W,H),x=ctx(p);x.fillStyle='#fff';x.fillRect(0,0,W,H);x.fillStyle='#1f5f8f';x.fillRect(60,60,56,56);x.fillStyle='#fff';x.fillRect(82,70,12,36);x.fillRect(70,82,36,12);
 x.fillStyle='#1b1b22';x.font='bold 34px Arial';x.fillText('Clínica Modelo',136,92);x.font='18px Arial';x.fillText('Documento fictício de exemplo',136,118);x.fillRect(60,146,580,3);
 x.font='bold 30px Arial';x.fillText('Receituário',60,214);x.font='22px Arial';['Paciente: Pessoa A','','Uso oral','','1. Medicamento Exemplo 500 mg','    Tomar 1 comprimido a cada 12 horas','    por 7 dias.','','2. Vitamina Exemplo','    Tomar 1 cápsula ao dia, pela manhã.','','Retorno em 30 dias.'].forEach((t,i)=>x.fillText(t,60,268+i*36));
 x.strokeStyle='#1b3f9c';x.lineWidth=3;x.beginPath();x.moveTo(380,800);x.bezierCurveTo(410,730,430,850,460,780);x.bezierCurveTo(480,730,500,830,530,790);x.lineTo(600,775);x.stroke();x.fillRect(360,822,270,2);x.font='18px Arial';x.fillText('Dra. Helena Prado',415,848);x.fillText('28/12/2026',60,848);
 x.strokeStyle='#b3263a';x.lineWidth=3;x.strokeRect(80,730,190,62);x.fillStyle='#b3263a';x.font='bold 20px Arial';x.fillText('CARIMBO',125,768);
 const w=1200,h=1500,o=mk(w,h),y=ctx(o),g=y.createLinearGradient(0,0,w,h);g.addColorStop(0,tom[0]);g.addColorStop(1,tom[1]);y.fillStyle=g;y.fillRect(0,0,w,h);
 for(let i=0;i<70;i++){y.strokeStyle=`rgba(40,20,8,${.05+i%5*.03})`;y.lineWidth=1+i%4;y.beginPath();y.moveTo(0,i*22);y.bezierCurveTo(400,i*22+20*Math.sin(i),800,i*22-18*Math.cos(i*2),w,i*22+8);y.stroke()}
 y.save();y.shadowColor='#0009';y.shadowBlur=30;y.shadowOffsetX=12;y.shadowOffsetY=16;y.fillStyle='#ddd';y.beginPath();Q.forEach(q=>y.lineTo(...q));y.fill();y.restore();
 const M=homography(Q,[[0,0],[W,0],[W,H],[0,H]]),S=x.getImageData(0,0,W,H).data,I=y.getImageData(0,0,w,h),D=I.data;
 for(let j=0,t=0;j<h;j++)for(let i=0;i<w;i++,t+=4){const z=M[6]*i+M[7]*j+1,u=(M[0]*i+M[1]*j+M[2])/z,v=(M[3]*i+M[4]*j+M[5])/z;if(u>=0&&v>=0&&u<W-1&&v<H-1){const a=u|0,b=v|0,fx=u-a,fy=v-b,p=(b*W+a)*4,e=[1,.95,.84];for(let c=0;c<3;c++)D[t+c]=e[c]*((S[p+c]*(1-fx)+S[p+4+c]*fx)*(1-fy)+(S[p+W*4+c]*(1-fx)+S[p+W*4+4+c]*fx)*fy)}
  const s=1/(1+Math.exp(-(i*.8+j*.55-1010)/45)),l=(1.0-.22*j/h)*(1-.42*s);D[t]*=l;D[t+1]*=l;D[t+2]*=l*1.03}
 y.putImageData(I,0,0);return o}
return{giro,mesa,borda,shrink,detect,warp,clean,turn,example}})();
// PDF simples: uma imagem JPEG por página, em tamanho A4 quando a proporção é de folha
const PDF=(()=>{
const bytes=b=>{const s=atob(b),a=new Uint8Array(s.length);for(let i=0;i<s.length;i++)a[i]=s.charCodeAt(i);return a};
const b64=a=>{let s='';for(let i=0;i<a.length;i+=32768)s+=String.fromCharCode.apply(null,a.subarray(i,i+32768));return btoa(s)};
function make(P){const parts=[],off=[];let n=0;const add=x=>{const a=typeof x=='string'?Uint8Array.from(x,c=>c.charCodeAt(0)):x;parts.push(a);n+=a.length},obj=(i,f)=>{off[i]=n;add(i+' 0 obj\n');f();add('\nendobj\n')};
 add('%PDF-1.4\n%\xe2\xe3\xcf\xd3\n');obj(1,()=>add('<</Type/Catalog/Pages 2 0 R>>'));obj(2,()=>add(`<</Type/Pages/Count ${P.length}/Kids[${P.map((_,i)=>3+i*3+' 0 R').join(' ')}]>>`));
 P.forEach((p,i)=>{const k=3+i*3,r=Math.max(p.w,p.h)/Math.min(p.w,p.h),a4=Math.abs(r-1.414)<.02;let w=p.w<p.h?595.28:841.89;if(!a4)w=p.w<p.h?595.28:Math.min(841.89,595.28);const W=w.toFixed(2),H=(w*p.h/p.w).toFixed(2),j=bytes(p.j),c=`q ${W} 0 0 ${H} 0 0 cm /I Do Q`;
  obj(k,()=>add(`<</Type/Page/Parent 2 0 R/MediaBox[0 0 ${W} ${H}]/Resources<</XObject<</I ${k+1} 0 R>>>>/Contents ${k+2} 0 R>>`));
  obj(k+1,()=>{add(`<</Type/XObject/Subtype/Image/Width ${p.w}/Height ${p.h}/ColorSpace/DeviceRGB/BitsPerComponent 8/Filter/DCTDecode/Length ${j.length}>>\nstream\n`);add(j);add('\nendstream')});
  obj(k+2,()=>add(`<</Length ${c.length}>>\nstream\n${c}\nendstream`))});
 const x=n,t=3+P.length*3;add(`xref\n0 ${t}\n0000000000 65535 f \n`);for(let i=1;i<t;i++)add(String(off[i]).padStart(10,'0')+' 00000 n \n');add(`trailer\n<</Size ${t}/Root 1 0 R>>\nstartxref\n${x}\n%%EOF`);
 const o=new Uint8Array(n);let z=0;for(const a of parts){o.set(a,z);z+=a.length}return b64(o)}
// devolve as páginas do PDF como imagens
function pages(b){const a=bytes(b),s=atob(b),re=/\/DCTDecode\/Length (\d+)>>\nstream\n/g,o=[];let x;while((x=re.exec(s))){const i=x.index+x[0].length,n=+x[1];o.push(URL.createObjectURL(new Blob([a.subarray(i,i+n)],{type:'image/jpeg'})));re.lastIndex=i+n}if(!o.length)throw new Error('este PDF não abre aqui; use “Abrir PDF”.');return o}
// primeira página em base64
function first(b){const s=atob(b),x=/\/DCTDecode\/Length (\d+)>>\nstream\n/.exec(s);return btoa(s.substr(x.index+x[0].length,+x[1]))}
return{make,pages,bytes,first}})();
{
const $=i=>document.getElementById(i),m=$('m'),esc=x=>String(x==null?'':x).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const PAGINA='https://renanxcunha.github.io/cadernos/',API=window.API_CADERNOS||'';
// a chave do aparelho chega depois do # (não é enviada ao GitHub) e fica guardada neste aparelho
let chave='';const guarda=k=>{chave=k;try{k?localStorage.setItem('cadernos-chave',k):localStorage.removeItem('cadernos-chave')}catch(_){}};
if(API){try{chave=localStorage.getItem('cadernos-chave')||''}catch(_){}}
const daURL=()=>(/^#chave=([0-9a-f]{64})$/.exec(location.hash)||[])[1];
const srv=(f,...a)=>API?fetch(API,{method:'POST',credentials:'omit',referrerPolicy:'no-referrer',headers:{'Content-Type':'text/plain;charset=utf-8'},body:JSON.stringify({chave,f,a})}).then(r=>{if(!r.ok)throw new Error('o Google não respondeu. Tente de novo.');return r.json()}).then(r=>{if(r.semChave){guarda('');conexao();throw new Error('este aparelho não está conectado.')}if(!r.ok)throw new Error(r.erro);return r.r}):new Promise((ok,no)=>google.script.run.withSuccessHandler(ok).withFailureHandler(no)[f](...a));
const P={home:'M4 11 12 4l8 7v9h-5v-6H9v6H4z',cam:'M4 8h3l2-3h6l2 3h3v11H4zM12 16.5a3.5 3.5 0 1 0 0-7 3.5 3.5 0 0 0 0 7z',find:'M11 18a7 7 0 1 0 0-14 7 7 0 0 0 0 14zM16 16l4 4',ask:'M4 5h16v14H4zM4 13h5l1 2h4l1-2h5',clock:'M12 20a8 8 0 1 0 0-16 8 8 0 0 0 0 16zM12 8v4l3 2',pin:'M12 21s7-6 7-11a7 7 0 1 0-14 0c0 5 7 11 7 11zM12 12a2 2 0 1 0 0-4 2 2 0 0 0 0 4z',turn:'M5 12a7 7 0 1 0 2-5M5 4v4h4',prev:'M15 5l-7 7 7 7',next:'M9 5l7 7-7 7',sheet:'M6 3h8l4 4v14H6zM14 3v4h4',plus:'M12 5v14M5 12h14',send:'M4 12 20 4l-5 16-4-7zM11 13l9-9',key:'M14 10a4 4 0 1 0-3.5 4L13 16.500h2v2h2v2h3v-3l-6-5.500z'};
const I=n=>`<svg class="i" viewBox="0 0 24 24" aria-hidden="true"><path d="${P[n]}"/></svg>`;
let PC=[],fp='',B=[],CF=6,D=[],E=[],mini={},cache={},q='',tab=-1,lastB=-1,S=null,drag=null,timer,hist=[],cur='inicio',busy=false;
const br=x=>x?x.slice(0,10).split('-').reverse().join('/'):'',hour=x=>x.slice(11,16),pl=(n,a='documento',b=a+'s')=>n+' '+(n==1?a:b);
const norm=x=>String(x).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const fix=d=>({...d,b:+d.caderno,s:d.aba===''?-1:+d.aba});
const sorted=a=>[...a].sort((x,y)=>y.registrado.localeCompare(x.registrado)),inB=b=>sorted(D.filter(d=>d.b==b));
const where=d=>B[d.b].nome+(d.s<0?'':' > '+B[d.b].abas[d.s]);
const say=(x,t=3500)=>{$('say').textContent=x;clearTimeout(timer);timer=setTimeout(()=>$('say').textContent='',t)};
const fail=e=>{console.error(e);say('Não deu certo: '+(e&&e.message||'verifique a internet e tente de novo.'),7000)};
const card=(d,full)=>`<a href="#doc-${d.id}" style="--c:${B[d.b].cor}"><div class="thumb"><div class="paper">${mini[d.id]?`<img src="${mini[d.id]}" alt="">`:`<i class="wait" data-m="${d.id}"></i>`}</div></div><b>${esc(d.tipo)}</b><small>${esc(d.emissor)||'&nbsp;'}</small><small>${full?esc(where(d)):br(d.dataDoc||d.registrado)}</small></a>`;
async function thumbs(){const ids=[...document.querySelectorAll('[data-m]')].map(x=>x.dataset.m).filter(i=>!(i in mini)).slice(0,24);if(!ids.length)return;ids.forEach(i=>mini[i]='');try{const o=await srv('minis',ids);for(const i of ids){mini[i]=o[i]||'';const x=document.querySelector(`[data-m="${i}"]`);if(x&&mini[i]){const g=new Image();g.src=mini[i];g.alt='';x.replaceWith(g)}}}catch(e){ids.forEach(i=>delete mini[i]);return}thumbs()}
const opts=(b,s)=>B.map((c,i)=>c.abas.length?`<optgroup label="${c.nome}">${c.abas.map((t,j)=>`<option value="${i},${j}" ${b==i&&s==j?'selected':''}>${c.nome} > ${t}</option>`).join('')}</optgroup>`:`<option value="${i},-1" ${b==i?'selected':''}>${c.nome}</option>`).join('');
const campo=(id,t,v,x='')=>`<label>${t}<input class="txt" id="${id}" value="${esc(v)}" ${x}></label>`;
// quem é o paciente deste documento, entre os nomes da família
const quem=v=>PC.find(p=>norm(v).includes(norm(p)))||'';
const pessoa=(pre,b,v)=>b!=0?campo(pre+'-pessoa','Pessoa',v||''):`<fieldset><legend>Paciente</legend><div class="row">${PC.map(p=>`<button type="button" class="btn" data-pac="${pre}|${p}" aria-pressed="${quem(v)==p}">${p}</button>`).join('')}</div><input type="hidden" id="${pre}-pessoa" value="${esc(quem(v)||v||'')}"></fieldset>`;
function menu(){const a=(h,i,t,c='',e='')=>`<a href="#${h}" class="${c}" ${cur==h?'aria-current="page"':''}>${I(i)}${t}${e}</a>`,n=inB(CF).length;
 $('nav').innerHTML='<strong>Cadernos</strong>'+a('digitalizar','cam','Digitalizar','go',E.length?`<em>${E.length}</em>`:'')+a('inicio','home','Início')+a('busca','find','Buscar')+a('caderno-'+CF,'ask','Conferir','',n?`<em>${n}</em>`:'')+B.slice(0,CF).map((b,i)=>`<a class="bk" href="#caderno-${i}" ${cur=='caderno-'+i?'aria-current="page"':''} style="--c:${b.cor}"><i></i>${b.nome}<em>${inB(i).length}</em></a>`).join('')+'<span class="bk" style="flex:1"></span>'+a('atalho','key','Botão do iPhone','bk')}
const V={
inicio(){m.innerHTML=`<div class="bar"><h1>Meus cadernos</h1><a class="find fake" href="#busca">${I('find')}<span>Buscar documentos</span></a></div>${E.length?`<a class="wait-bar" href="#digitalizar"><b>${pl(E.length,'foto')} na Entrada</b><span>Conferir e guardar</span></a>`:''}
<div class="shelf">${B.slice(0,CF).map((b,i)=>`<a class="book" href="#caderno-${i}" style="--c:${b.cor}"><span>${b.nome}<small>${pl(inB(i).length)}</small></span></a>`).join('')}</div>${D.length?`<h2>Registrados por último</h2><div class="docs">${sorted(D).slice(0,10).map(d=>card(d,1)).join('')}</div>`:`<div class="first"><h2>Seu arquivo está vazio</h2><p>Digitalize o primeiro papel para começar.</p><a class="btn main" href="#digitalizar">${I('cam')}Digitalizar</a></div>`}<p class="only"><a href="#atalho">Botão do iPhone</a></p>`;thumbs()},
caderno(b){b=+b;if(!B[b])return V.inicio();if(b!=lastB){tab=-1;lastB=b;fp=''}const c=B[b],tot=inB(b),all=b==0&&fp?tot.filter(d=>quem(d.pessoa)==fp):tot,l=all.filter(d=>tab<0||d.s==tab);
 m.innerHTML=`<div class="top" style="--c:${c.cor}"><div class="crumb"><a href="#inicio">Início</a> / ${c.nome}</div><h1>${c.nome}</h1><div class="tabs">${['Tudo',...c.abas].map((t,i)=>`<button data-tab="${i-1}" aria-pressed="${tab==i-1}">${t} ${i?all.filter(d=>d.s==i-1).length:all.length}</button>`).join('')}</div></div>${b==0?`<div class="row pac" role="group" aria-label="Filtrar por paciente">${['',...PC].map(p=>`<button class="btn" data-fp="${p}" aria-pressed="${fp==p}">${p||'Todos'} ${p?tot.filter(d=>quem(d.pessoa)==p).length:tot.length}</button>`).join('')}</div>`:''}<div class="docs" style="margin-top:26px">${l.map(d=>card(d)).join('')}</div>${l.length?'':`<p class="none">${b==CF?'Nada para conferir. Tudo está no caderno certo.':fp?'Nenhum documento de '+fp+' aqui.':'Ainda não há documentos aqui.'}</p>`}`;thumbs()},
doc(i){const d=D.find(x=>x.id==i);if(!d)return V.inicio();const l=inB(d.b).filter(x=>d.b!=lastB||((tab<0||d.s!=tab||x.s==tab)&&(!fp||quem(d.pessoa)!=fp||quem(x.pessoa)==fp))),k=l.indexOf(d),go=(x,t,ic)=>`<a class="btn" ${x?`href="#doc-${x.id}"`:'aria-disabled="true"'}>${ic=='prev'?I(ic)+t:t+I(ic)}</a>`;
 m.innerHTML=`<div class="crumb"><a href="#inicio">Início</a> / <a href="#caderno-${d.b}">${B[d.b].nome}</a>${d.s<0?'':` / <a href="#caderno-${d.b}" data-to="${d.s}">${B[d.b].abas[d.s]}</a>`}</div>
<div class="one"><div class="stage" id="pgs">${mini[d.id]?`<img class="blur" src="${mini[d.id]}" alt="">`:'<p class="note">Abrindo o documento</p>'}</div><div><h1 style="font-size:28px">${esc(d.tipo)}</h1><dl>${[['Quem emitiu',d.emissor],[d.b==0?'Paciente':'Pessoa',d.pessoa],['Data do documento',br(d.dataDoc)]].filter(x=>x[1]).map(x=>`<div><dt>${x[0]}</dt><dd>${esc(x[1])}</dd></div>`).join('')}</dl>
<div class="row" style="margin-bottom:12px">${go(l[k-1],'Anterior','prev')}${go(l[k+1],'Próximo','next')}</div><div class="row" style="margin-bottom:16px"><button class="btn main" id="envia" data-env="${d.id}" disabled>${I('send')}Enviar por WhatsApp</button><a class="btn" target="_blank" rel="noopener" href="${esc(d.link)}">Abrir PDF</a></div><p class="note" id="env" aria-live="polite"></p>
<details><summary>Editar ou mudar de caderno</summary>${campo('e-tipo','Nome',d.tipo)}${campo('e-emissor','Quem emitiu',d.emissor)}<div id="e-pw">${pessoa('e',d.b,d.pessoa)}</div>${campo('e-data','Data do documento',d.dataDoc,'type="date"')}<label>Guardar em<select id="e-onde">${opts(d.b,d.s)}</select></label><div class="row"><button class="btn main" data-edit="${d.id}">Salvar alterações</button><button class="btn" data-del="${d.id}">Excluir</button></div></details>
<div class="quiet"><div>${I('clock')}Registrado em ${br(d.registrado)} às ${hour(d.registrado)}</div>${d.lugar?`<div>${I('pin')}${esc(d.lugar)}</div>`:''}<div>${I('sheet')}PDF, ${pl(+d.paginas,'página')}</div></div></div></div>`;abrir(d.id)},
busca(){m.innerHTML=`<div class="bar"><h1>Buscar</h1><div class="find">${I('find')}<input id="q" type="search" placeholder="Tipo, pessoa, lugar ou palavra do papel" aria-label="Buscar documentos" value="${esc(q)}"></div></div><p class="note" id="qn" aria-live="polite"></p><div class="docs" id="qr"></div>`;hits();$('q').focus({preventScroll:true})},
digitalizar(){if(S)return tela();
 m.innerHTML=`<div class="bar"><h1>Digitalizar</h1></div>${E.length?`<h2>Na Entrada</h2><div class="fila">${E.map(e=>`<div><span><b>${br(e.registrado)} às ${hour(e.registrado)}</b><small>${esc(e.lugar)||'Sem lugar'}</small></span><button class="btn main" data-ent="${e.id}">Corrigir e guardar</button><button class="btn" data-tira="${e.id}">Descartar</button></div>`).join('')}</div>`:''}<div class="drop">${I('cam')}<h2>Fotografe a folha inteira</h2><p>Não precisa ficar reta. Evite dedo ou objeto sobre o texto.</p><input type="file" id="f" accept="image/*" multiple><label for="f" class="btn">Tirar ou escolher foto</label></div>`},
atalho(){m.innerHTML=`<h1>Botão do iPhone</h1><p style="max-width:60ch;margin:10px 0 18px">O atalho “Guardar documento” envia a foto direto para a Entrada, sem passar pela galeria. Ele precisa da senha abaixo. Não mostre a senha a ninguém.</p><div class="row"><button class="btn main" id="ver">Mostrar senha do atalho</button>${API?'':'<button class="btn" id="troca">Trocar senha</button>'}</div><p id="pw" class="pw" aria-live="polite"></p>${API?`<h2 style="margin-top:32px">Este aparelho</h2><p style="max-width:60ch;margin:8px 0 14px">Ele está conectado por uma chave guardada só aqui. Se perder o aparelho, abra a versão com login do Google e toque em “Desconectar todos”.</p><button class="btn" id="sair">Desconectar este aparelho</button>`:`<h2 style="margin-top:32px">App sem a barra do Google</h2><p style="max-width:60ch;margin:8px 0 14px">Faça isto no aparelho que vai usar. A chave dá acesso aos documentos: não envie o endereço a ninguém.</p><div class="row"><button class="btn main" id="conecta">Conectar este aparelho</button><button class="btn" id="todos">Desconectar todos</button></div><div id="cx" class="row" style="margin-top:14px"></div>`}`}};
// aparelho sem chave, ou chave recém-chegada que ainda precisa ir para o ícone da Tela de Início
function conexao(nova){$('nav').innerHTML='<strong>Cadernos</strong>';m.innerHTML=nova?`<div class="first"><h1>Aparelho conectado</h1><p>No iPhone, falta criar o ícone, sem sair desta tela:</p><ol><li>Toque em Compartilhar, no Safari.</li><li>Toque em <b>Adicionar à Tela de Início</b>.</li><li>Abra o app pelo ícone novo.</li></ol><p class="note">O ícone leva a chave junto. Não envie este endereço a ninguém.</p><button class="btn main" id="usar">Usar no navegador</button></div>`:`<div class="first"><h1>Conectar aparelho</h1><p>Abra a versão com login do Google, entre em <b>Botão do iPhone</b> e toque em <b>Conectar este aparelho</b>.</p><a class="btn main" target="_blank" rel="noopener" href="${window.LOGIN_CADERNOS}">Abrir com login do Google</a><label style="width:100%">Ou cole a chave copiada<input class="txt" id="ck" autocomplete="off" autocapitalize="off" spellcheck="false" type="password"></label><button class="btn" id="cole">Conectar</button></div>`}
function hits(){const k=norm(q.trim()),l=sorted(D).filter(d=>k&&k.split(/\s+/).every(w=>norm([d.tipo,d.emissor,d.pessoa,d.lugar,br(d.dataDoc),br(d.registrado),where(d),d.texto].join(' ')).includes(w)));$('qn').textContent=k?pl(l.length)+(l.length==1?' encontrado':' encontrados'):'Procura também nas palavras escritas no papel.';$('qr').innerHTML=l.slice(0,60).map(d=>card(d,1)).join('');thumbs()}
async function abrir(id){try{if(!cache[id]){const b=await srv('pdf',id);cache[id]={p:PDF.pages(b),b}}if(cur!='doc-'+id)return;$('pgs').innerHTML=cache[id].p.map((u,i)=>`<img src="${u}" alt="Página ${i+1}">`).join('');$('envia').disabled=false}catch(e){fail(e)}}
// nome do arquivo que vai para outra pessoa: tipo, paciente e quem emitiu, sem datas
const nomeEnvio=d=>([d.tipo,d.b==0?quem(d.pessoa)||d.pessoa:d.pessoa,d.emissor].filter(Boolean).join(' - ').replace(/[\/\\:*?"<>|]+/g,' ').replace(/\s+/g,' ').trim()||'Documento')+'.pdf';
let direto=true;
// abre a folha de compartilhar do aparelho com o PDF; se a página não puder, oferece uma tela própria para enviar
async function enviar(d){const c=cache[d.id];if(!c)return;const nome=nomeEnvio(d),f=new File([PDF.bytes(c.b)],nome,{type:'application/pdf'});
 if(direto&&navigator.canShare&&navigator.canShare({files:[f]}))try{await navigator.share({files:[f]});return}catch(e){if(e.name=='AbortError')return;direto=false}
 const j=JSON.stringify(nome).replace(/</g,'\\u003c'),h='<!DOCTYPE html><html lang="pt-BR"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+esc(nome)+'</title><style>body{margin:0;font:17px/1.5 system-ui;background:#17181d;color:#fff;padding:24px;text-align:center}button,a{display:block;width:100%;box-sizing:border-box;font:700 18px system-ui;min-height:54px;line-height:54px;border:0;border-radius:14px;background:#ffd23f;color:#17181d;margin:0 0 12px;text-decoration:none}[hidden]{display:none}a{background:#31333d;color:#fff}img{width:100%;max-width:520px;background:#fff;margin-top:12px}p{overflow-wrap:anywhere}</style><p>'+esc(nome)+'</p><button id="b">Escolher WhatsApp</button><a id="a">Baixar PDF</a><p id="t"></p><img alt="" src="data:image/jpeg;base64,'+PDF.first(c.b)+'"><script>const n='+j+',s=atob("'+c.b+'"),u=new Uint8Array(s.length);for(let i=0;i<s.length;i++)u[i]=s.charCodeAt(i);const f=new File([u],n,{type:"application/pdf"}),a=document.getElementById("a"),b=document.getElementById("b");a.href=URL.createObjectURL(f);a.download=n;b.hidden=!(navigator.canShare&&navigator.canShare({files:[f]}));b.onclick=()=>navigator.share({files:[f]}).catch(e=>{if(e.name!="AbortError")document.getElementById("t").textContent="Este navegador não deixou enviar direto. Toque em Baixar PDF e anexe no WhatsApp."})<\/script></html>';
 if(API){if($('env')){$('env').innerHTML='<a class="btn main">Baixar PDF</a>';const x=$('env').firstChild;x.href=URL.createObjectURL(f);x.download=nome}return}
 if($('env'))$('env').innerHTML='<a class="btn main" target="_blank" href="'+URL.createObjectURL(new Blob([h],{type:'text/html'}))+'">Continuar o envio</a>'}

/* ---- digitalização ---- */
const nova=(img,ent)=>{const src=Scan.shrink(img,2400),r=Scan.detect(src);return{src,quad:r.q,sure:r.ok,mode:'cor',spin:0,ent}};
const novoS=()=>({pages:[],n:0,ents:[],reg:'',lugar:'',texto:'',f:{},read:0,b:CF,s:-1});
async function carregar(u){const i=new Image();i.src=u;await i.decode();return i}
async function arquivos(fs){S=S||novoS();const first=!S.pages.length;let bad=0;for(const f of fs){const u=URL.createObjectURL(f);try{S.pages.push(nova(await carregar(u)))}catch(_){bad++}URL.revokeObjectURL(u)}if(bad)say('Uma foto não pôde ser aberta. Use JPEG, PNG ou HEIC tirada no iPhone.');if(!S.pages.length){S=null;return V.digitalizar()}S.n=first?0:S.pages.length-1;tela();lerTudo()}
async function daEntrada(id){const e=E.find(x=>x.id==id);if(!e)return;say('Abrindo a foto',20000);try{const i=await carregar('data:image/jpeg;base64,'+await srv('fotoEntrada',id));S=S||novoS();if(!S.reg){S.reg=e.registrado;S.lugar=e.lugar}S.ents.push(id);S.pages.push(nova(i,id));S.n=S.pages.length-1;say('');if(cur!='digitalizar')go('digitalizar');else tela();lerTudo()}catch(x){fail(x)}}
const pronta=p=>p.out=Scan.turn(Scan.clean(Scan.warp(p.src,p.quad),p.mode),p.spin);
const jpg=(c,q)=>c.toDataURL('image/jpeg',q);
async function lerTudo(){for(const p of S.pages){if(p.lida)continue;p.lida=1;const s=S;s.read++;estado();try{const r=await srv('lerTexto',jpg(Scan.shrink(p.out||pronta(p),1700),.82).split(',')[1],p.ent||'');p.texto=r.texto;if(!s.sug||(!s.sug.certo&&r.certo)){s.sug=r;if(S==s)sugerir(r)}}catch(e){console.error(e)}s.read--;if(S!=s)return;estado()}}
function sugerir(r){const set=(k,v)=>{if(!S.f[k]&&$('s-'+k)){$('s-'+k).value=v;S[k]=v}};set('tipo',r.tipo);set('emissor',r.emissor);set('pessoa',r.pessoa);set('data',r.dataDoc);if(!S.f.onde&&$('s-onde')){S.b=r.caderno;S.s=r.aba;$('s-onde').value=r.caderno+','+r.aba;$('s-pw').innerHTML=pessoa('s',S.b,S.pessoa)}}
function estado(){const x=$('st');if(!x||!S)return;x.textContent=S.read?'Lendo o texto para sugerir o caderno':S.sug?(S.sug.certo?'Caderno sugerido pelo texto. Confira antes de guardar.':'Não reconheci o tema. Escolha o caderno ou deixe em Conferir.'):'Não consegui ler o texto. Preencha à mão.';$('save').disabled=!!S.read||busy}
function tela(){const p=S.pages[S.n];
 m.innerHTML=`<div class="bar"><div><h1>Digitalizar</h1><p class="note">${p.sure?'Folha encontrada. Arraste os pontos se quiser ajustar.':'Não achei as bordas. Arraste os pontos até os cantos da folha.'}</p></div><button class="btn" id="again">Cancelar</button></div>
<div class="row pgs">${S.pages.map((_,i)=>`<button class="btn" data-pg="${i}" aria-pressed="${i==S.n}">Página ${i+1}</button>`).join('')}<input type="file" id="f" accept="image/*" multiple><label for="f" class="btn">${I('plus')}Página</label>${E.some(e=>!S.ents.includes(e.id))?'<button class="btn" id="mais">Juntar próxima da Entrada</button>':''}${S.pages.length>1?'<button class="btn" id="sai">Remover esta</button>':''}</div>
<div class="scan"><figure><figcaption>Foto original</figcaption><div class="pic" id="pic"><svg viewBox="0 0 1 1" preserveAspectRatio="none"><polygon id="pg"/></svg>${[0,1,2,3].map(i=>`<button data-c="${i}" aria-label="Canto ${i+1}, use as setas para mover"></button>`).join('')}</div></figure><figure><figcaption>Documento pronto</figcaption><canvas id="out"></canvas></figure>
<div class="side"><div class="row" style="margin-bottom:16px">${[['cor','Cor limpa'],['pb','Preto e branco'],['original','Sem tratamento']].map(([k,t])=>`<button class="btn" data-mode="${k}" aria-pressed="${p.mode==k}">${t}</button>`).join('')}<button class="btn" id="rot">${I('turn')}Girar</button></div><p class="note" id="st" aria-live="polite" style="margin-bottom:12px"></p>
<label>Guardar em<select id="s-onde">${opts(S.b,S.s)}</select></label>${campo('s-tipo','Nome',S.tipo||'')}${campo('s-emissor','Quem emitiu',S.emissor||'')}<div id="s-pw">${pessoa('s',S.b,S.pessoa)}</div>${campo('s-data','Data do documento',S.data||'','type="date"')}${campo('s-lugar','Lugar',S.lugar||'')}<button class="btn main" id="save" style="width:100%">Guardar no caderno</button></div></div>`;
 $('pic').prepend(p.src);place();render();estado()}
function place(){const p=S.pages[S.n];$('pg').setAttribute('points',p.quad.map(x=>x.join()).join(' '));document.querySelectorAll('[data-c]').forEach((b,i)=>{b.style.left=p.quad[i][0]*100+'%';b.style.top=p.quad[i][1]*100+'%'})}
function render(){const f=pronta(S.pages[S.n]),o=$('out');if(!o)return;o.width=f.width;o.height=f.height;o.getContext('2d').drawImage(f,0,0)}
const agora=()=>{const t=new Date(),z=n=>String(n).padStart(2,'0');return`${t.getFullYear()}-${z(t.getMonth()+1)}-${z(t.getDate())}T${z(t.getHours())}:${z(t.getMinutes())}`};
async function salvar(){if(busy)return;busy=true;$('save').disabled=true;$('save').textContent='Guardando';const s=S;try{
 const outs=s.pages.map(p=>p.out||pronta(p)),[b,a]=$('s-onde').value.split(',');let c=Scan.shrink(outs[0],340),k=.7,th=jpg(c,k);while(th.length>48000&&k>.2)th=jpg(c,k-=.12);if(th.length>48000)th=jpg(Scan.shrink(outs[0],200),.4);
 const d={pdf:PDF.make(outs.map(o=>({w:o.width,h:o.height,j:jpg(o,.86).split(',')[1]}))),mini:th,paginas:outs.length,caderno:b,aba:a,tipo:$('s-tipo').value,emissor:$('s-emissor').value,pessoa:$('s-pessoa').value,dataDoc:$('s-data').value,lugar:$('s-lugar').value,texto:s.pages.map(p=>p.texto||'').join('\n'),registrado:s.reg||agora(),entradas:s.ents,originais:s.pages.filter(p=>!p.ent).map(p=>jpg(Scan.shrink(p.src,2000),.8).split(',')[1])};
 const r=fix(await srv('guardar',d));D.push(r);mini[r.id]=th;E=E.filter(e=>!s.ents.includes(e.id));S=null;busy=false;lastB=r.b;tab=r.s;go('doc-'+r.id,true);say('Guardado em '+where(r))}catch(e){busy=false;if($('save')){$('save').disabled=false;$('save').textContent='Guardar no caderno'}fail(e)}}

/* ---- navegação ---- */
function go(h,troca){if(h==cur&&!troca){route();return}if(!troca)hist.push(cur);cur=h;if(API)history[troca?'replaceState':'pushState']({h},'','#'+h);else try{google.script.history[troca?'replace':'push']({h},{},h)}catch(_){}route();scrollTo(0,0);if(h!='busca')m.focus({preventScroll:true})}
function route(){menu();const k=cur.indexOf('-'),r=k<0?cur:cur.slice(0,k);(V[r]||V.inicio)(k<0?undefined:cur.slice(k+1))}
document.addEventListener('click',async e=>{const x=e.target.closest('button,a');if(!x)return;const k=x.dataset;
 if(x.tagName=='A'){const h=x.getAttribute('href')||'';if(h[0]=='#'&&h.length>1){e.preventDefault();if(k.to){lastB=+h.split('-')[1];tab=+k.to}go(h.slice(1))}return}
 if(k.pac){const[a,p]=k.pac.split('|'),h=$(a+'-pessoa');h.value=h.value==p?'':p;if(a=='s'&&S){S.pessoa=h.value;S.f.pessoa=1}x.closest('.row').querySelectorAll('button').forEach(z=>z.setAttribute('aria-pressed',z.dataset.pac==a+'|'+h.value))}
 else if('fp'in k){fp=k.fp;V.caderno(0);document.querySelector(`[data-fp="${fp}"]`).focus()}
 else if(k.tab){tab=+k.tab;V.caderno(lastB);document.querySelector(`[data-tab="${tab}"]`).focus()}
 else if(k.mode){S.pages[S.n].mode=k.mode;document.querySelectorAll('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',b==x));render()}
 else if(k.env)enviar(D.find(d=>d.id==k.env));
 else if(k.pg){S.n=+k.pg;tela()}
 else if(k.ent)daEntrada(k.ent);
 else if(x.id=='mais')daEntrada(E.find(e=>!S.ents.includes(e.id)).id);
 else if(x.id=='sai'){const p=S.pages.splice(S.n,1)[0];if(p.ent)S.ents=S.ents.filter(i=>i!=p.ent);S.n=Math.max(0,S.n-1);tela()}
 else if(x.id=='again'){S=null;V.digitalizar()}
 else if(x.id=='rot'){S.pages[S.n].spin++;render()}
 else if(x.id=='save')salvar();
 else if(k.tira||k.del){if(!k.sure){k.sure=1;x.textContent='Confirmar';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent=k.tira?'Descartar':'Excluir';x.classList.remove('risk')},4000);return}
  x.disabled=true;try{if(k.tira){await srv('descartarEntrada',k.tira);E=E.filter(e=>e.id!=k.tira);say('Foto enviada para a lixeira do Drive');route()}else{const d=D.find(d=>d.id==k.del);await srv('excluir',k.del);D=D.filter(z=>z!=d);say('Documento enviado para a lixeira do Drive');go('caderno-'+d.b,true)}}catch(z){x.disabled=false;fail(z)}}
 else if(k.edit){x.disabled=true;const[b,a]=$('e-onde').value.split(',');try{const r=fix(await srv('editar',k.edit,{tipo:$('e-tipo').value,emissor:$('e-emissor').value,pessoa:$('e-pessoa').value,dataDoc:$('e-data').value,caderno:b,aba:a}));D=D.map(d=>d.id==r.id?r:d);lastB=r.b;tab=-1;route();say('Alterações salvas em '+where(r))}catch(z){x.disabled=false;fail(z)}}
 else if(x.id=='ver'||x.id=='troca'){x.disabled=true;try{$('pw').textContent=(await srv(x.id=='ver'?'atalho':'trocarSenha')).senha;if(x.id=='troca')say('Senha trocada. Atualize o atalho no iPhone.')}catch(z){fail(z)}x.disabled=false}
 else if(x.id=='conecta'){x.disabled=true;try{const k=(await srv('conectar')).chave;$('cx').innerHTML=`<a class="btn main" target="_blank" rel="noopener noreferrer" href="${PAGINA}#chave=${k}">Abrir o app conectado</a><button class="btn" id="copia">Copiar chave</button>`;$('copia').onclick=async()=>{try{await navigator.clipboard.writeText(k);say('Chave copiada')}catch(z){fail(z)}}}catch(z){fail(z)}x.disabled=false}
 else if(x.id=='todos'||x.id=='sair'){if(!k.sure){k.sure=1;const t=x.textContent;x.textContent='Confirmar';x.classList.add('risk');setTimeout(()=>{delete k.sure;x.textContent=t;x.classList.remove('risk')},4000);return}if(x.id=='sair'){guarda('');D=[];E=[];mini={};cache={};conexao()}else try{await srv('desconectarTodos');say('Todos os aparelhos foram desconectados')}catch(z){fail(z)}}
 else if(x.id=='usar'){history.replaceState(null,'',location.pathname);inicio()}
 else if(x.id=='cole'){const v=$('ck').value.trim().replace(/^.*#chave=/,'');if(!/^[0-9a-f]{64}$/.test(v)){say('Essa chave não está completa.');return}guarda(v);inicio()}
 else if(x.id=='retry')inicio()});
document.addEventListener('change',e=>{const x=e.target;if(x.id=='f'&&x.files.length)arquivos([...x.files]);if(x.id=='s-onde'){S.f.onde=1;[S.b,S.s]=x.value.split(',').map(Number)}if(x.id=='s-onde'||x.id=='e-onde'){const a=x.id[0];$(a+'-pw').innerHTML=pessoa(a,+x.value.split(',')[0],$(a+'-pessoa').value)}});
document.addEventListener('input',e=>{const x=e.target;if(x.id=='q'){q=x.value;hits()}else if(S&&/^s-(?!onde)/.test(x.id)){const k=x.id.slice(2);S.f[k]=1;S[k]=x.value}});
const cl=v=>Math.min(1,Math.max(0,v));
document.addEventListener('pointerdown',e=>{const b=e.target.closest('[data-c]');if(b){drag=+b.dataset.c;b.setPointerCapture(e.pointerId)}});
document.addEventListener('pointermove',e=>{if(drag==null||!S)return;const r=$('pic').getBoundingClientRect();S.pages[S.n].quad[drag]=[cl((e.clientX-r.left)/r.width),cl((e.clientY-r.top)/r.height)];place()});
for(const t of['pointerup','pointercancel'])document.addEventListener(t,()=>{if(drag!=null){drag=null;render()}});
document.addEventListener('keydown',e=>{const b=e.target.closest?.('[data-c]'),k={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key];if(!k)return;if(b){e.preventDefault();const i=+b.dataset.c,Q=S.pages[S.n].quad;Q[i]=[cl(Q[i][0]+k[0]*.005),cl(Q[i][1]+k[1]*.005)];place();render()}
 else if(k[0]&&cur.startsWith('doc-')&&!/SELECT|INPUT/.test(e.target.tagName)){const a=document.querySelectorAll('.one .row a')[k[0]>0?1:0],h=a&&a.getAttribute('href');if(h)go(h.slice(1))}});
if(API)addEventListener('popstate',()=>{if(!chave||daURL())return;cur=location.hash.slice(1)||'inicio';route()});else try{google.script.history.setChangeHandler(e=>{cur=(e.state&&e.state.h)||'inicio';route()})}catch(_){}
async function inicio(){m.innerHTML='<p class="none">Abrindo seus cadernos</p>';try{const r=await srv('dados');B=r.cadernos;CF=r.conferir;PC=r.pacientes;D=r.docs.map(fix);E=r.entrada;if(E.length){cur='digitalizar';route();if(E.length==1)daEntrada(E[0].id)}else route()}catch(e){if(API&&!chave)return;m.innerHTML=`<h1>Não consegui abrir os cadernos</h1><p style="margin:12px 0">${esc(e.message)}</p><button class="btn main" id="retry">Tentar de novo</button>`}}
if(API){const k=daURL(),app=navigator.standalone||matchMedia('(display-mode: standalone)').matches;if(k){guarda(k);if(app){history.replaceState(null,'',location.pathname);inicio()}else conexao(true)}else chave?inicio():conexao()}else inicio();
}
