online=true
let auth=location.hash.slice(1)||sessionStorage.getItem('seat')
history.replaceState(null,'','/')
let busy=false,last='',version,setup
async function ask(req){
 try{
 const res=await fetch('/seat',{method:'POST',headers:{Authorization:'Bearer '+auth,'Content-Type':'application/json'},body:JSON.stringify({...req,version,setup})})
 if(!res.ok) return {error:'无法访问，请用主持端提供的个人链接重新进入'}
 $('conn').textContent=''
 return await res.json()
 }catch{
 $('conn').textContent='连接中断，正在重试。请核对主持端是否开启。'
 return {error:'无法连接主持端'}
 }
}
function show(r){
 me=r.me;setup=r.setup;version=r.version;data=r.data;v=r.view
 $('undo').hidden=true
 document.title=seat(me)+' · 惨剧轮回'
 document.querySelector('header small').textContent='Lean 分席房间 / '+seat(me)
 if(!data.sec){
 document.querySelectorAll('header button').forEach(b=>b.remove())
 $('edit')?.remove()
 }
 $('mask').hidden=true
 render()
}
async function refresh(){
 if(busy)return
 busy=true
 try{
 let r=await ask({op:'view'})
 if(r.error){$('loading').textContent=r.error;return}
 let snapshot=JSON.stringify(r)
 if(snapshot!==last){last=snapshot;show(r)}
 }finally{busy=false}
}
async function go(op,args={}){
 if(busy){
 const expected=version
 setTimeout(()=>{if(version===expected)go(op,args)},90)
 return
 }
 busy=true
 try{
 const r=await ask({op,...args})
 if(r.error){$(op==='start'?'err':'error').textContent=r.error;return}
 if(op==='start')$('edit').close()
 if(op!=='page')last=JSON.stringify(r)
 show(r)
 }finally{busy=false}
}
function start(d){go('start',{data:d})}
function reset(){if(confirm('重置四席的对局？'))start(data)}
async function join(){
 if(!auth){$('loading').textContent='请使用主持端提供的个人链接进入';return}
 cat=await ask({op:'catalog'})
 if(cat.error){$('loading').textContent=cat.error;return}
 sessionStorage.setItem('seat',auth)
 await refresh()
 setInterval(refresh,1100)
}
join()